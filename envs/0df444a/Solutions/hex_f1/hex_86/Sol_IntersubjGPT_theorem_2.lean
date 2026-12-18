-- Prove2me | solution 1 for IntersubjGPT.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:06:25.308279+00:00
-- url     : https://prove2.me/submissions/0c6a0ca1-87de-4275-aecb-23d0a834b6c2

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

open IntersubjGPT
open scoped InnerProductSpace

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator `T` with `Re⟨T x, x⟩ = 0` kills `x` (via `T = √T √T`). -/
private lemma t2_pos_apply_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
    (hx : RCLike.re ⟪T x, x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T with hRdef
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have h1 : ⟪T x, x⟫_ℂ = ⟪R x, R x⟫_ℂ := by
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R x) x
  have h2 : R x = 0 := by
    rw [h1, inner_self_eq_norm_sq] at hx
    simpa using hx
  rw [← hRR, ContinuousLinearMap.mul_apply, h2, map_zero]

/-- `0 ≤ b ≤ a` implies `ker a ⊆ ker b`. -/
private lemma t2_ker_le {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.ker (a : H →ₗ[ℂ] H) ≤ LinearMap.ker (b : H →ₗ[ℂ] H) := by
  intro x hx
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  apply t2_pos_apply_eq_zero hb
  have h1 : 0 ≤ RCLike.re ⟪b x, x⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).re_inner_nonneg_left x
  have h2 : 0 ≤ RCLike.re ⟪(a - b) x, x⟫_ℂ :=
    ((ContinuousLinearMap.le_def b a).mp hba).re_inner_nonneg_left x
  simp only [ContinuousLinearMap.sub_apply, hx, zero_sub, inner_neg_left, map_neg] at h2
  linarith

/-- In finite dimension, `0 ≤ b ≤ a` implies `range b ⊆ range a`. -/
private lemma t2_range_le [FiniteDimensional ℂ H] {a b : H →L[ℂ] H} (hb : 0 ≤ b) (hba : b ≤ a) :
    LinearMap.range (b : H →ₗ[ℂ] H) ≤ LinearMap.range (a : H →ₗ[ℂ] H) := by
  have ha : 0 ≤ a := hb.trans hba
  have hsa := ((ContinuousLinearMap.nonneg_iff_isPositive a).mp ha).isSymmetric
  have hsb := ((ContinuousLinearMap.nonneg_iff_isPositive b).mp hb).isSymmetric
  exact (ContinuousLinearMap.ker_le_ker_iff_range_le_range hsb hsa).mp (t2_ker_le hb hba)

/-- A POVM whose distinct elements have trivially intersecting ranges is intersubjective
(finite dimension). -/
private lemma t2_isIS [FiniteDimensional ℂ H] {X : Type*} [Fintype X] (A : X → H →L[ℂ] H)
    (hA : IsPOVM A)
    (hr : ∀ x x', x ≠ x' →
      LinearMap.range (A x : H →ₗ[ℂ] H) ⊓ LinearMap.range (A x' : H →ₗ[ℂ] H) = ⊥) :
    IsIntersubjective (qEffects H) 1 A := by
  classical
  intro B hB
  obtain ⟨⟨hBeff, _⟩, hB1, hB2⟩ := hB
  have hoff : ∀ x x', x ≠ x' → B (x, x') = 0 := by
    intro x x' hxx'
    have hb0 : 0 ≤ B (x, x') := (hBeff (x, x')).1
    have hle1 : B (x, x') ≤ A x := by
      rw [← hB1 x]
      exact Finset.single_le_sum (f := fun y => B (x, y)) (fun i _ => (hBeff (x, i)).1)
        (Finset.mem_univ x')
    have hle2 : B (x, x') ≤ A x' := by
      rw [← hB2 x']
      exact Finset.single_le_sum (f := fun y => B (y, x')) (fun i _ => (hBeff (i, x')).1)
        (Finset.mem_univ x)
    have hbot : LinearMap.range (B (x, x') : H →ₗ[ℂ] H) = ⊥ := by
      rw [eq_bot_iff, ← hr x x' hxx']
      exact le_inf (t2_range_le hb0 hle1) (t2_range_le hb0 hle2)
    ext v
    have hv : (B (x, x') : H →ₗ[ℂ] H) v ∈ LinearMap.range (B (x, x') : H →ₗ[ℂ] H) :=
      LinearMap.mem_range_self _ v
    rw [hbot, Submodule.mem_bot] at hv
    simpa using hv
  have hdiag : ∑ x, B (x, x) = ∑ x, A x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hB1 x, Finset.sum_eq_single x (fun y _ hy => hoff x y (Ne.symm hy))
      (fun h => absurd (Finset.mem_univ x) h)]
  rw [hdiag, hA.2, one_smul]

end General

section Extra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Cauchy–Schwarz inequality for the positive form `(u, z) ↦ ⟨a u, z⟩`. -/
private lemma t2_cs {a : H →L[ℂ] H} (ha : 0 ≤ a) (u z : H) :
    ‖⟪a u, z⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪a u, u⟫_ℂ * RCLike.re ⟪a z, z⟫_ℂ := by
  set R := CFC.sqrt a with hRdef
  have hRR : R * R = a := CFC.sqrt_mul_sqrt_self a ha
  have hR : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have e1 : ∀ y y' : H, ⟪a y, y'⟫_ℂ = ⟪R y, R y'⟫_ℂ := by
    intro y y'
    rw [← hRR, ContinuousLinearMap.mul_apply]
    exact hR.isSymmetric (R y) y'
  rw [e1 u z, e1 u u, e1 z z, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have h := norm_inner_le_norm (𝕜 := ℂ) (R u) (R z)
  have h0 : 0 ≤ ‖⟪R u, R z⟫_ℂ‖ := norm_nonneg _
  calc ‖⟪R u, R z⟫_ℂ‖ ^ 2 ≤ (‖R u‖ * ‖R z‖) ^ 2 := by gcongr
    _ = ‖R u‖ ^ 2 * ‖R z‖ ^ 2 := by ring

/-- If `w = a u` with `a ≥ 0`, a small multiple of `|w⟩⟨w|` lies below `a`. -/
private lemma t2_rankOne_le {a : H →L[ℂ] H} (ha : 0 ≤ a) (u : H) (c : ℝ)
    (hc : RCLike.re ⟪a u, u⟫_ℂ ≤ c) :
    ketBra ((((c + 1)⁻¹ : ℝ) : ℂ) • a u) ≤ a := by
  have hapos := (ContinuousLinearMap.nonneg_iff_isPositive a).mp ha
  have hu0 : 0 ≤ RCLike.re ⟪a u, u⟫_ℂ := hapos.re_inner_nonneg_left u
  have hc0 : 0 ≤ c := le_trans hu0 hc
  set k : ℝ := (c + 1)⁻¹ with hk
  have hk0 : 0 < k := by rw [hk]; positivity
  set v : H := ((k : ℝ) : ℂ) • a u with hv
  rw [ContinuousLinearMap.le_def]
  refine ⟨hapos.isSymmetric.sub (InnerProductSpace.isPositive_rankOne_self v).isSymmetric,
    fun z => ?_⟩
  have hz0 : 0 ≤ RCLike.re ⟪a z, z⟫_ℂ := hapos.re_inner_nonneg_left z
  have hcs := t2_cs ha u z
  -- the value of the form on `z`
  have e2 : RCLike.re ⟪(a - ketBra v) z, z⟫_ℂ = RCLike.re ⟪a z, z⟫_ℂ - ‖⟪v, z⟫_ℂ‖ ^ 2 := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub]
    congr 1
    simp only [ketBra, InnerProductSpace.rankOne_apply, inner_smul_left]
    rw [RCLike.conj_mul]
    norm_cast
  have e3 : ‖⟪v, z⟫_ℂ‖ = k * ‖⟪a u, z⟫_ℂ‖ := by
    rw [hv, inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk0]
  show 0 ≤ RCLike.re ⟪(a - ketBra v) z, z⟫_ℂ
  rw [e2, e3]
  have hkc : k ^ 2 * c ≤ 1 := by
    rw [hk, inv_pow, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have : (k * ‖⟪a u, z⟫_ℂ‖) ^ 2 ≤ RCLike.re ⟪a z, z⟫_ℂ := by
    calc (k * ‖⟪a u, z⟫_ℂ‖) ^ 2 = k ^ 2 * ‖⟪a u, z⟫_ℂ‖ ^ 2 := by ring
      _ ≤ k ^ 2 * (RCLike.re ⟪a u, u⟫_ℂ * RCLike.re ⟪a z, z⟫_ℂ) := by gcongr
      _ ≤ k ^ 2 * (c * RCLike.re ⟪a z, z⟫_ℂ) := by gcongr
      _ = (k ^ 2 * c) * RCLike.re ⟪a z, z⟫_ℂ := by ring
      _ ≤ 1 * RCLike.re ⟪a z, z⟫_ℂ := by gcongr
      _ = RCLike.re ⟪a z, z⟫_ℂ := one_mul _
  linarith

end Extra

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) (hA : IsPOVM A) :
    IsIntersubjective (qEffects H) 1 A ↔
      ∀ x x', x ≠ x' →
        LinearMap.range (A x : H →ₗ[ℂ] H) ⊓ LinearMap.range (A x' : H →ₗ[ℂ] H) = ⊥ := by
  classical
  refine ⟨fun hIS => ?_, fun hr => t2_isIS A hA hr⟩
  intro x x' hxx'
  rw [eq_bot_iff]
  rintro w ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
  rw [Submodule.mem_bot]
  simp only [ContinuousLinearMap.coe_coe] at hu₁ hu₂
  have hA0 : ∀ y, 0 ≤ A y := fun y => (hA.1 y).1
  have hA1 : ∀ y, A y ≤ 1 := fun y => (hA.1 y).2
  have hr1 : 0 ≤ RCLike.re ⟪A x u₁, u₁⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hA0 x)).re_inner_nonneg_left u₁
  have hr2 : 0 ≤ RCLike.re ⟪A x' u₂, u₂⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hA0 x')).re_inner_nonneg_left u₂
  set c : ℝ := RCLike.re ⟪A x u₁, u₁⟫_ℂ + RCLike.re ⟪A x' u₂, u₂⟫_ℂ with hc
  set k : ℝ := (c + 1)⁻¹ with hk
  have hk0 : k ≠ 0 := by rw [hk]; exact inv_ne_zero (by linarith)
  set v : H := ((k : ℝ) : ℂ) • w with hv
  set P : H →L[ℂ] H := ketBra v with hP
  have hP1 : P ≤ A x := by
    have := t2_rankOne_le (hA0 x) u₁ c (by linarith)
    rwa [hu₁] at this
  have hP2 : P ≤ A x' := by
    have := t2_rankOne_le (hA0 x') u₂ c (by linarith)
    rwa [hu₂] at this
  have hP0 : 0 ≤ P := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact InnerProductSpace.isPositive_rankOne_self v
  have h01 : (0 : H →L[ℂ] H) ≤ 1 := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_one
  -- a self-joint measurement moving weight `P` off the diagonal
  let D : X × X → H →L[ℂ] H := fun q =>
    (if q.1 = q.2 then A q.1 else 0) + (if q.1 = x ∧ q.2 = x' then P else 0) +
      (if q.1 = x' ∧ q.2 = x then P else 0) - (if q.1 = x ∧ q.2 = x then P else 0) -
      (if q.1 = x' ∧ q.2 = x' then P else 0)
  have hrow : ∀ y, ∑ y', D (y, y') = A y := by
    intro y
    simp only [D, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    abel
  have hcol : ∀ y', ∑ y, D (y, y') = A y' := by
    intro y'
    simp only [D, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases h1 : y' = x <;> by_cases h2 : y' = x' <;> simp [h1, h2, eq_comm]
  have heff : ∀ q, D q ∈ qEffects H := by
    rintro ⟨y, y'⟩
    by_cases hyy : y = y'
    · subst hyy
      by_cases h1 : y = x
      · subst h1
        have hne : ¬ (y = x') := hxx'
        simp only [D, if_true, hne, false_and, and_false, if_false, and_self, add_zero,
          sub_zero]
        exact ⟨sub_nonneg.mpr hP1, (sub_le_self _ hP0).trans (hA1 _)⟩
      · by_cases h2 : y = x'
        · subst h2
          simp only [D, if_true, h1, false_and, and_false, if_false, and_self, add_zero,
            sub_zero, zero_sub, zero_add]
          exact ⟨sub_nonneg.mpr hP2, (sub_le_self _ hP0).trans (hA1 _)⟩
        · simp only [D, if_true, h1, h2, false_and, and_false, if_false, add_zero, sub_zero]
          exact hA.1 y
    · by_cases h3 : y = x ∧ y' = x'
      · obtain ⟨rfl, rfl⟩ := h3
        have hne : ¬ (y' = y) := fun h => hxx' h.symm
        simp only [D, hyy, hne, if_false, and_self, if_true, false_and, and_false, zero_add,
          add_zero, sub_zero]
        exact ⟨hP0, hP1.trans (hA1 _)⟩
      · by_cases h4 : y = x' ∧ y' = x
        · obtain ⟨rfl, rfl⟩ := h4
          simp only [D, hyy, if_false, and_self, if_true, h3, zero_add, add_zero, sub_zero]
          simp only [hxx', false_and, and_false, if_false, sub_zero]
          try rw [zero_add]
          exact ⟨hP0, hP2.trans (hA1 _)⟩
        · have h5 : ¬ (y = x ∧ y' = x) := fun h => hyy (h.1.trans h.2.symm)
          have h6 : ¬ (y = x' ∧ y' = x') := fun h => hyy (h.1.trans h.2.symm)
          simp only [D, hyy, h3, h4, h5, h6, if_false, add_zero, sub_zero]
          exact ⟨le_refl _, h01⟩
  have hD : D ∈ JM (qEffects H) 1 A A := by
    refine ⟨⟨heff, ?_⟩, hrow, hcol⟩
    rw [Fintype.sum_prod_type]
    simp only [hrow]
    exact hA.2
  have hdiag : ∑ y, D (y, y) = 1 - P - P := by
    have e1 : ∑ y : X, (if y = x ∧ y = x' then P else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => if_neg fun h => hxx' (h.1.symm.trans h.2)
    have e2 : ∑ y : X, (if y = x' ∧ y = x then P else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => if_neg fun h => hxx' (h.2.symm.trans h.1)
    simp only [D, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, if_true, and_self,
      add_zero]
    rw [hA.2]
    simp [Finset.sum_ite_eq']
  have h := hIS D hD
  rw [hdiag, one_smul] at h
  have hPP : P + P ≤ 0 := by
    have h' := sub_nonneg.mpr h
    have e : 1 - P - P - 1 = -(P + P) := by abel
    rw [e, neg_nonneg] at h'
    exact h'
  have hPz : P = 0 := le_antisymm ((le_add_of_nonneg_left hP0).trans hPP) hP0
  have hv0 : v = 0 := by
    have h1 := congrArg (fun T : H →L[ℂ] H => T v) hPz
    simp only [hP, ketBra, InnerProductSpace.rankOne_apply, ContinuousLinearMap.zero_apply,
      smul_eq_zero, inner_self_eq_zero, or_self] at h1
    exact h1
  rw [hv, smul_eq_zero] at hv0
  rcases hv0 with h1 | h1
  · exact absurd (Complex.ofReal_eq_zero.mp h1) hk0
  · exact h1
