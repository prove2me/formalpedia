-- Prove2me | solution 1 for QBehNSA.remark_S5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:54:51.301024+00:00
-- url     : https://prove2.me/submissions/11c23875-53ce-494a-ac7b-3c39b92ed4b1

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models

open scoped InnerProductSpace

open QBehNSA
set_option linter.deprecated false

section S5
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The off-diagonal block `√(T − T²)` of the Halmos dilation. -/
private noncomputable def s5S (T : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun x : ℝ => Real.sqrt (x - x ^ 2)) T

private lemma s5_spec (T : H →L[ℂ] H) (hT : T.IsPositive ∧ (1 - T).IsPositive) :
    ∀ x ∈ spectrum ℝ T, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT.1) hx, ?_⟩
  have h1 : (1 : ℝ) - x ∈ spectrum ℝ (1 - T) := by
    have := spectrum.singleton_sub_eq (R := ℝ) T 1
    rw [map_one] at this
    rw [← this]
    exact Set.sub_mem_sub (Set.mem_singleton 1) hx
  have := spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hT.2) h1
  linarith

private lemma s5_S (T : H →L[ℂ] H) (hT : T.IsPositive ∧ (1 - T).IsPositive) :
    IsSelfAdjoint T ∧ IsSelfAdjoint (s5S T) ∧ s5S T * s5S T = T - T * T ∧ Commute T (s5S T) := by
  have hsa : IsSelfAdjoint T := hT.1.isSelfAdjoint
  refine ⟨hsa, cfc_predicate _ _, ?_, (Commute.cfc_real (Commute.refl T) _).symm⟩
  unfold s5S
  rw [← cfc_mul (fun x : ℝ => Real.sqrt (x - x ^ 2)) (fun x : ℝ => Real.sqrt (x - x ^ 2)) T]
  rw [cfc_congr (g := fun x : ℝ => x - x ^ 2) (fun x hx => by
    have := s5_spec T hT x hx
    exact Real.mul_self_sqrt (by nlinarith))]
  rw [cfc_sub (fun x : ℝ => x) (fun x : ℝ => x ^ 2) T, cfc_id' ℝ T, cfc_pow_id T 2, sq]

/-- The dilation space `H ⊗ ℂ² ⊗ ℂ²`, coordinates `(s, t)`: `s` Alice's ancilla, `t` Bob's. -/
private abbrev s5K (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  PiLp 2 (fun _ : Fin 2 × Fin 2 => H)

/-- The operator with operator-matrix entries `M i j`. -/
private noncomputable def s5op (M : Fin 2 × Fin 2 → Fin 2 × Fin 2 → (H →L[ℂ] H)) :
    s5K H →L[ℂ] s5K H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 × Fin 2 => H)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => ∑ j, (M i j).comp (ContinuousLinearMap.proj j)) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 × Fin 2 => H)).toContinuousLinearMap

private lemma s5op_apply (M : Fin 2 × Fin 2 → Fin 2 × Fin 2 → (H →L[ℂ] H)) (x : s5K H)
    (i : Fin 2 × Fin 2) : s5op M x i = ∑ j, M i j (x j) := by
  simp [s5op]

/-- Alice's dilation: `m` acts on the first ancilla. -/
private noncomputable def s5DA (m : Fin 2 → Fin 2 → (H →L[ℂ] H)) : s5K H →L[ℂ] s5K H :=
  s5op (fun i j => if i.2 = j.2 then m i.1 j.1 else 0)

/-- Bob's dilation: `m` acts on the second ancilla. -/
private noncomputable def s5DB (m : Fin 2 → Fin 2 → (H →L[ℂ] H)) : s5K H →L[ℂ] s5K H :=
  s5op (fun i j => if i.1 = j.1 then m i.2 j.2 else 0)

private lemma s5DA_apply (m : Fin 2 → Fin 2 → (H →L[ℂ] H)) (x : s5K H) (s t : Fin 2) :
    s5DA m x (s, t) = ∑ s', m s s' (x (s', t)) := by
  rw [s5DA, s5op_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'
    simp [Ne.symm ht']
  · intro h; exact absurd (Finset.mem_univ t) h

private lemma s5DB_apply (m : Fin 2 → Fin 2 → (H →L[ℂ] H)) (x : s5K H) (s t : Fin 2) :
    s5DB m x (s, t) = ∑ t', m t t' (x (s, t')) := by
  rw [s5DB, s5op_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    simp [Ne.symm hs']
  · intro h; exact absurd (Finset.mem_univ s) h

private lemma s5DA_mul (m m' : Fin 2 → Fin 2 → (H →L[ℂ] H)) :
    s5DA m * s5DA m' = s5DA (fun s s'' => ∑ s', m s s' * m' s' s'') := by
  ext x ⟨s, t⟩
  rw [ContinuousLinearMap.mul_apply, s5DA_apply, s5DA_apply]
  simp only [s5DA_apply, map_sum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply]
  rw [Finset.sum_comm]

private lemma s5DB_mul (m m' : Fin 2 → Fin 2 → (H →L[ℂ] H)) :
    s5DB m * s5DB m' = s5DB (fun t t'' => ∑ t', m t t' * m' t' t'') := by
  ext x ⟨s, t⟩
  rw [ContinuousLinearMap.mul_apply, s5DB_apply, s5DB_apply]
  simp only [s5DB_apply, map_sum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply]
  rw [Finset.sum_comm]

private lemma s5_comm (m m' : Fin 2 → Fin 2 → (H →L[ℂ] H))
    (h : ∀ s s' t t', m s s' * m' t t' = m' t t' * m s s') :
    s5DA m * s5DB m' = s5DB m' * s5DA m := by
  ext x ⟨s, t⟩
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, s5DA_apply, s5DB_apply]
  simp only [s5DA_apply, s5DB_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t' _ => Finset.sum_congr rfl (fun s' _ => ?_))
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, h]

private lemma s5DA_symm (m : Fin 2 → Fin 2 → (H →L[ℂ] H))
    (h : ∀ s s' (x y : H), ⟪m s s' x, y⟫_ℂ = ⟪x, m s' s y⟫_ℂ) (x y : s5K H) :
    ⟪s5DA m x, y⟫_ℂ = ⟪x, s5DA m y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [s5DA_apply, sum_inner, inner_sum, h]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_comm]

private lemma s5DB_symm (m : Fin 2 → Fin 2 → (H →L[ℂ] H))
    (h : ∀ s s' (x y : H), ⟪m s s' x, y⟫_ℂ = ⟪x, m s' s y⟫_ℂ) (x y : s5K H) :
    ⟪s5DB m x, y⟫_ℂ = ⟪x, s5DB m y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [s5DB_apply, sum_inner, inner_sum, h]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]

/-- The Halmos dilation matrix `[[T, S], [S, 1 − T]]`. -/
private noncomputable def s5m (T : H →L[ℂ] H) : Fin 2 → Fin 2 → (H →L[ℂ] H) :=
  ![![T, s5S T], ![s5S T, 1 - T]]

private lemma s5m_idem (T : H →L[ℂ] H) (hT : T.IsPositive ∧ (1 - T).IsPositive) :
    (fun s s'' => ∑ s', s5m T s s' * s5m T s' s'') = s5m T := by
  obtain ⟨_, _, hS2, hTS⟩ := s5_S T hT
  funext s s''
  fin_cases s <;> fin_cases s'' <;> simp only [s5m, Fin.sum_univ_two] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one]
  · rw [hS2]; abel
  · rw [mul_sub, mul_one, hTS.eq]; abel
  · rw [sub_mul, one_mul, hTS.eq]; abel
  · rw [hS2]; noncomm_ring

private lemma s5m_symm (T : H →L[ℂ] H) (hT : T.IsPositive ∧ (1 - T).IsPositive) :
    ∀ s s' (x y : H), ⟪s5m T s s' x, y⟫_ℂ = ⟪x, s5m T s' s y⟫_ℂ := by
  obtain ⟨hTsa, hSsa, -, -⟩ := s5_S T hT
  have h1 : IsSelfAdjoint (1 - T) := hT.2.isSelfAdjoint
  intro s s' x y
  fin_cases s <;> fin_cases s' <;>
    simp only [s5m, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
  · exact hTsa.isSymmetric x y
  · exact hSsa.isSymmetric x y
  · exact hSsa.isSymmetric x y
  · exact h1.isSymmetric x y

private lemma s5m_comm (T T' : H →L[ℂ] H) (hc : Commute T T') :
    ∀ s s' t t', s5m T s s' * s5m T' t t' = s5m T' t t' * s5m T s s' := by
  have c1 : Commute T T' := hc
  have c2 : Commute T (s5S T') := (Commute.cfc_real hc.symm _).symm
  have c3 : Commute (s5S T) T' := Commute.cfc_real hc _
  have c4 : Commute (s5S T) (s5S T') := Commute.cfc_real c2 _
  have c5 : Commute (1 - T) T' := (Commute.one_left _).sub_left c1
  have c6 : Commute (1 - T) (s5S T') := (Commute.one_left _).sub_left c2
  have c7 : Commute T (1 - T') := (Commute.one_right _).sub_right c1
  have c8 : Commute (s5S T) (1 - T') := (Commute.one_right _).sub_right c3
  have c9 : Commute (1 - T) (1 - T') := (Commute.one_right _).sub_right c5
  intro s s' t t'
  fin_cases s <;> fin_cases s' <;> fin_cases t <;> fin_cases t' <;>
    simp only [s5m, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one] <;>
    first | exact c1.eq | exact c2.eq | exact c3.eq | exact c4.eq | exact c5.eq | exact c6.eq |
      exact c7.eq | exact c8.eq | exact c9.eq

private lemma s5_projA (T : H →L[ℂ] H) (hT : T.IsPositive ∧ (1 - T).IsPositive) :
    IsStarProjection (s5DA (s5m T)) :=
  ⟨by show s5DA (s5m T) * s5DA (s5m T) = s5DA (s5m T); rw [s5DA_mul, s5m_idem T hT],
    LinearMap.IsSymmetric.isSelfAdjoint (fun x y => s5DA_symm _ (s5m_symm T hT) x y)⟩

private lemma s5_projB (T : H →L[ℂ] H) (hT : T.IsPositive ∧ (1 - T).IsPositive) :
    IsStarProjection (s5DB (s5m T)) :=
  ⟨by show s5DB (s5m T) * s5DB (s5m T) = s5DB (s5m T); rw [s5DB_mul, s5m_idem T hT],
    LinearMap.IsSymmetric.isSelfAdjoint (fun x y => s5DB_symm _ (s5m_symm T hT) x y)⟩

/-- The dilated vector `ψ ⊗ |0⟩ ⊗ |0⟩`. -/
private noncomputable def s5ψ (ψ : H) : s5K H := PiLp.single 2 ((0 : Fin 2), (0 : Fin 2)) ψ

private lemma s5ψ_apply (ψ : H) (i : Fin 2 × Fin 2) :
    s5ψ ψ i = if i = (0, 0) then ψ else 0 := by
  by_cases h : i = (0, 0)
  · subst h; simp [s5ψ]
  · simp [s5ψ, h]

private lemma s5_inner (ψ : H) (v : s5K H) : ⟪s5ψ ψ, v⟫_ℂ = ⟪ψ, v (0, 0)⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 2))]
  · rw [s5ψ_apply, if_pos rfl]
  · intro i _ hi
    rw [s5ψ_apply, if_neg hi, inner_zero_left]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma s5_A0 (ψ : H) (m : Fin 2 → Fin 2 → (H →L[ℂ] H)) :
    s5DA m (s5ψ ψ) (0, 0) = m 0 0 ψ := by
  rw [s5DA_apply, Fin.sum_univ_two, s5ψ_apply, s5ψ_apply]
  simp

private lemma s5_B0 (ψ : H) (m : Fin 2 → Fin 2 → (H →L[ℂ] H)) :
    s5DB m (s5ψ ψ) (0, 0) = m 0 0 ψ := by
  rw [s5DB_apply, Fin.sum_univ_two, s5ψ_apply, s5ψ_apply]
  simp

private lemma s5_AB0 (ψ : H) (m m' : Fin 2 → Fin 2 → (H →L[ℂ] H)) :
    s5DA m (s5DB m' (s5ψ ψ)) (0, 0) = m 0 0 (m' 0 0 ψ) := by
  rw [s5DA_apply, Fin.sum_univ_two, s5DB_apply, s5DB_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [s5ψ_apply]
  simp

end S5

/-- **Remark S5 (commuting binary POVMs).** arXiv:2609.18865v1, Remark S5, p. 8. The projection
formulation of the commuting model also covers commuting binary POVMs: if `E_i`, `G_j` are positive
contractions (`0 ≤ E_i ≤ I`, `0 ≤ G_j ≤ I`) on a complex Hilbert space with `E_i G_j = G_j E_i`
for all `i, j` (no same-party commutation), `ψ` is a unit vector and
`p(a,b|i,j) = ⟨ψ, E^a_i G^b_j ψ⟩` with `E^1_i = E_i`, `E^0_i = I − E_i` (likewise `G`), then `p`
belongs to the projection model `C_qc`. Any finite input sets `X`, `Y`. -/
theorem solution (X Y : Type) [Fintype X] [Fintype Y] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ψ : H) (hψ : ‖ψ‖ = 1)
    (E : X → H →L[ℂ] H) (G : Y → H →L[ℂ] H)
    (hE : ∀ i, (E i).IsPositive ∧ (1 - E i).IsPositive)
    (hG : ∀ j, (G j).IsPositive ∧ (1 - G j).IsPositive)
    (hcomm : ∀ i j, E i * G j = G j * E i) (p : Behavior X Y 2 2)
    (hp : ∀ a b i j, (p (a, b, i, j) : ℂ) = ⟪ψ, (outcomeOp (E i) a * outcomeOp (G j) b) ψ⟫_ℂ) :
    p ∈ Cqc X Y := by
  refine ⟨s5K H, inferInstance, inferInstance, inferInstance, s5ψ ψ,
    fun i => s5DA (s5m (E i)), fun j => s5DB (s5m (G j)), ?_, fun i => s5_projA _ (hE i),
    fun j => s5_projB _ (hG j), fun i j => s5_comm _ _ (s5m_comm _ _ (hcomm i j)), ?_⟩
  · rw [s5ψ, PiLp.norm_single, hψ]
  · intro a b i j
    rw [hp, s5_inner]
    have e00 : ∀ T : H →L[ℂ] H, s5m T 0 0 = T := fun T => by simp [s5m]
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
      simp only [outcomeOp, if_pos rfl, if_neg h01, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, PiLp.sub_apply,
        s5_A0, s5_B0, s5_AB0, s5ψ_apply, if_true, e00]
