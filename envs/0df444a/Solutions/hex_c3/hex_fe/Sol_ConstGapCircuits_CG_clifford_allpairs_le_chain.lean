-- Prove2me | solution 1 for ConstGapCircuits.CG.clifford_allpairs_le_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:42:52.518127+00:00
-- url     : https://prove2.me/submissions/26df6308-7cc0-4dfe-850e-7b647f680ef4

import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
import Theorems.hex_26.hex_4e.Thm_ConstGapCircuits_CG_invariantProjector_spec

open ConstGapCircuits
open scoped Matrix.Norms.L2Operator


namespace APRAux

def qperm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Qubits n) where
  toFun y := y ∘ σ
  invFun y := y ∘ σ.symm
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

@[simp] theorem qperm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Qubits n) : qperm σ y = y ∘ σ := rfl

theorem conj_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mat n) :
    (qperm σ).permMatrix ℂ * A * star ((qperm σ).permMatrix ℂ) = A.submatrix (qperm σ) (qperm σ) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_submatrix]
  rfl

theorem perm_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (qperm σ).permMatrix ℂ * star ((qperm σ).permMatrix ℂ) = 1 := by
  have := conj_perm σ 1
  rw [mul_one] at this
  rw [this, Matrix.submatrix_one_equiv]

noncomputable def phase {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ :=
  if Equiv.Perm.sign (qperm σ) = 1 then 1
  else Complex.exp (((Real.pi / (Fintype.card (Qubits n) : ℝ) : ℝ) : ℂ) * Complex.I)

theorem phase_mul_star {n : ℕ} (σ : Equiv.Perm (Fin n)) : phase σ * star (phase σ) = 1 := by
  unfold phase
  split_ifs
  · simp
  · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp

theorem phase_det {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    phase σ ^ Fintype.card (Qubits n) * ((Equiv.Perm.sign (qperm σ) : ℤ) : ℂ) = 1 := by
  unfold phase
  rcases Int.units_eq_one_or (Equiv.Perm.sign (qperm σ)) with h | h
  · simp [h]
  · rw [if_neg (by rw [h]; decide), h]
    rw [← Complex.exp_nat_mul]
    have hN : (Fintype.card (Qubits n) : ℝ) ≠ 0 := by positivity
    have : (Fintype.card (Qubits n) : ℂ) * (((Real.pi / (Fintype.card (Qubits n) : ℝ) : ℝ) : ℂ) * Complex.I)
        = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [this, Complex.exp_pi_mul_I]
    simp

noncomputable def Wmat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Mat n := phase σ • (qperm σ).permMatrix ℂ

theorem Wmat_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) : Wmat σ ∈ SU n := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · unfold Wmat
    rw [star_smul, smul_mul_smul_comm, perm_unitary, phase_mul_star, one_smul]
  · unfold Wmat
    rw [Matrix.det_smul, Matrix.det_permutation]
    simpa using phase_det σ

noncomputable def W {n : ℕ} (σ : Equiv.Perm (Fin n)) : SU n := ⟨Wmat σ, Wmat_mem σ⟩

theorem W_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : SU n) :
    ((W σ * U * (W σ)⁻¹ : SU n) : Mat n) = (U : Mat n).submatrix (qperm σ) (qperm σ) := by
  show Wmat σ * (U : Mat n) * star (Wmat σ) = _
  unfold Wmat
  rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, phase_mul_star, one_smul,
    conj_perm]


theorem supp_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (A : Mat n)
    (hA : supportedMatrix T A) :
    supportedMatrix (T.map σ.toEmbedding) (A.submatrix (qperm σ) (qperm σ)) := by
  obtain ⟨B, hB⟩ := hA
  refine ⟨fun u u' => B (fun i : T => u ⟨σ i, Finset.mem_map_of_mem _ i.2⟩)
    (fun i : T => u' ⟨σ i, Finset.mem_map_of_mem _ i.2⟩), ?_⟩
  intro x y
  rw [Matrix.submatrix_apply, hB]
  have hc : (∀ i, i ∉ T → (qperm σ x) i = (qperm σ y) i) ↔
      (∀ j, j ∉ T.map σ.toEmbedding → x j = y j) := by
    constructor
    · intro h j hj
      have := h (σ.symm j) (by
        intro hm; apply hj; rw [Finset.mem_map_equiv]; exact hm)
      simpa using this
    · intro h i hi
      exact h (σ i) (by rw [Finset.mem_map_equiv]; simpa using hi)
  by_cases h1 : ∀ j, j ∉ T.map σ.toEmbedding → x j = y j
  · rw [if_pos (hc.mpr h1), if_pos h1]
    rfl
  · rw [if_neg (fun h => h1 (hc.mp h)), if_neg h1]

theorem map_map_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (S.map σ.toEmbedding).map σ.symm.toEmbedding = S := by
  ext i; simp [Finset.mem_map_equiv]

theorem submatrix_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mat n) :
    (A.submatrix (qperm σ) (qperm σ)).submatrix (qperm σ.symm) (qperm σ.symm) = A := by
  ext x y
  simp only [Matrix.submatrix_apply, qperm_apply]
  congr 1 <;> funext i <;> simp

theorem lu_transport {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (U V : SU n)
    (hV : (V : Mat n) = (U : Mat n).submatrix (qperm σ) (qperm σ)) (hU : U ∈ localUnitary S) :
    V ∈ localUnitary (S.map σ.toEmbedding) := by
  intro A hA
  have hA0 : supportedMatrix Sᶜ (A.submatrix (qperm σ.symm) (qperm σ.symm)) := by
    have := supp_map σ.symm _ A hA
    have heq : ((S.map σ.toEmbedding)ᶜ).map σ.symm.toEmbedding = Sᶜ := by
      ext i; simp [Finset.mem_map_equiv]
    rwa [heq] at this
  have h := hU _ hA0
  have h2 : ((U : Mat n) * A.submatrix (qperm σ.symm) (qperm σ.symm)).submatrix (qperm σ) (qperm σ) =
      (A.submatrix (qperm σ.symm) (qperm σ.symm) * (U : Mat n)).submatrix (qperm σ) (qperm σ) := by rw [h]
  rw [← Matrix.submatrix_mul_equiv _ _ _ (qperm σ) _, ← Matrix.submatrix_mul_equiv _ _ _ (qperm σ) _] at h2
  have hback : (A.submatrix (qperm σ.symm) (qperm σ.symm)).submatrix (qperm σ) (qperm σ) = A := by
    have := submatrix_symm σ.symm A
    simpa using this
  rw [hback, ← hV] at h2
  exact h2

theorem lu_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (U : SU n) :
    U ∈ localUnitary S ↔ W σ * U * (W σ)⁻¹ ∈ localUnitary (S.map σ.toEmbedding) := by
  constructor
  · exact lu_transport σ S U _ (W_conj σ U)
  · intro h
    have := lu_transport σ.symm _ (W σ * U * (W σ)⁻¹) U (by rw [W_conj, submatrix_symm]) h
    rwa [map_map_symm] at this

theorem smul_submatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : ℂ) (A : Mat n) :
    (c • A).submatrix (qperm σ) (qperm σ) = c • A.submatrix (qperm σ) (qperm σ) := by
  ext; simp

theorem pauli_submatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → Fin 4) :
    (pauli p).submatrix (qperm σ) (qperm σ) = pauli (p ∘ σ.symm) := by
  ext x y
  simp only [Matrix.submatrix_apply, qperm_apply, pauli, Function.comp_apply]
  exact (Equiv.prod_comp σ (fun j => pauliSingle (p (σ.symm j)) (x j) (y j))).symm.trans (by simp) |>.symm

theorem W_mem_clifford {n : ℕ} (σ : Equiv.Perm (Fin n)) : W σ ∈ clifford n := by
  show W σ ∈ Subgroup.normalizer (specialPauliSet n)
  rw [Subgroup.mem_set_normalizer_iff]
  intro U
  constructor
  · rintro ⟨k, p, hp⟩
    refine ⟨k, p ∘ σ.symm, ?_⟩
    rw [W_conj, hp, smul_submatrix, pauli_submatrix]
  · rintro ⟨k, p, hp⟩
    refine ⟨k, p ∘ σ, ?_⟩
    rw [W_conj] at hp
    have : ((U : Mat n).submatrix (qperm σ) (qperm σ)).submatrix (qperm σ.symm) (qperm σ.symm) =
        (Complex.I ^ (k : ℕ) • pauli p).submatrix (qperm σ.symm) (qperm σ.symm) := by rw [hp]
    rw [submatrix_symm, smul_submatrix, pauli_submatrix] at this
    rw [this]
    simp

end APRAux


namespace APRAux

theorem mat_ext_mulVec {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ v, Matrix.mulVec A v = Matrix.mulVec B v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa only [Matrix.toLin'_apply] using h v)

theorem eq_of_fixed {d : ℕ} (E F : Matrix (Fin d) (Fin d) ℂ)
    (hE : E * E = E ∧ E.IsHermitian) (hF : F * F = F ∧ F.IsHermitian)
    (h : ∀ v, Matrix.mulVec E v = v ↔ Matrix.mulVec F v = v) : E = F := by
  have hFE : F * E = E := mat_ext_mulVec _ _ fun v => by
    rw [← Matrix.mulVec_mulVec]
    apply (h _).mp
    rw [Matrix.mulVec_mulVec, hE.1]
  have hEF : E * F = F := mat_ext_mulVec _ _ fun v => by
    rw [← Matrix.mulVec_mulVec]
    apply (h _).mpr
    rw [Matrix.mulVec_mulVec, hF.1]
  have h1 : E * F = E := by
    have := congrArg Matrix.conjTranspose hFE
    rwa [Matrix.conjTranspose_mul, hE.2.eq, hF.2.eq] at this
  rw [← h1, hEF]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem rep_conj (ρ : UnitaryRep G) (g k : G) :
    (ρ.hom (g * k * g⁻¹) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) =
      (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
        star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
  rw [map_mul, map_mul, map_inv]
  rfl

theorem star_mul_rep (ρ : UnitaryRep G) (g : G) :
    star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = 1 :=
  Unitary.star_mul_self_of_mem (ρ.hom g).prop

theorem rep_mul_star (ρ : UnitaryRep G) (g : G) :
    (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = 1 :=
  Unitary.mul_star_self_of_mem (ρ.hom g).prop

theorem proj_conj (K K' : ClosedSubgroup G) (g : G) (hK : ∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ K')
    (ρ : UnitaryRep G) :
    (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * subgroupProjector K ρ *
      star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = subgroupProjector K' ρ := by
  set R : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) with hR
  obtain ⟨hP1, hP2, -, hP4⟩ := CG.subgroupProjector_spec K ρ
  obtain ⟨hQ1, hQ2, -, hQ4⟩ := CG.subgroupProjector_spec K' ρ
  have hsr := star_mul_rep ρ g
  have hrs := rep_mul_star ρ g
  rw [← hR] at hsr hrs
  apply eq_of_fixed _ _ ⟨?_, ?_⟩ ⟨hQ1, hQ2⟩
  · intro v
    rw [hQ4 v]
    constructor
    · intro hv k' hk'
      have hk : g⁻¹ * k' * g ∈ K := by
        rw [hK]; simpa [mul_assoc] using hk'
      have hw : Matrix.mulVec (subgroupProjector K ρ) (Matrix.mulVec (star R) v) = Matrix.mulVec (star R) v := by
        have := congrArg (Matrix.mulVec (star R)) hv
        rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, hsr, one_mul,
          ← Matrix.mulVec_mulVec] at this
        exact this
      have hfix := (hP4 _).mp hw _ hk
      have e1 : k' = g * (g⁻¹ * k' * g) * g⁻¹ := by group
      rw [e1, rep_conj, ← hR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix, Matrix.mulVec_mulVec, hrs,
        Matrix.one_mulVec]
    · intro hv
      have hw : Matrix.mulVec (subgroupProjector K ρ) (Matrix.mulVec (star R) v) = Matrix.mulVec (star R) v := by
        rw [hP4]
        intro k hk
        have := hv _ ((hK k).mp hk)
        rw [rep_conj, ← hR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
        have := congrArg (Matrix.mulVec (star R)) this
        rwa [Matrix.mulVec_mulVec, hsr, Matrix.one_mulVec] at this
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec, hrs, Matrix.one_mulVec]
  · calc R * subgroupProjector K ρ * star R * (R * subgroupProjector K ρ * star R)
        = R * (subgroupProjector K ρ * (star R * R) * subgroupProjector K ρ) * star R := by
          simp only [mul_assoc]
      _ = R * subgroupProjector K ρ * star R := by rw [hsr, mul_one, hP1, mul_assoc]
  · show Matrix.conjTranspose (R * subgroupProjector K ρ * star R) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP2.eq, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, star_star, mul_assoc]

theorem inv_conj (ρ : UnitaryRep G) (g : G) :
    (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * invariantProjector ρ *
      star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = invariantProjector ρ := by
  obtain ⟨-, hP2, hP3, -⟩ := CG.invariantProjector_spec ρ
  rw [hP3 g]
  have := congrArg star (hP3 g)
  rw [star_mul, Matrix.star_eq_conjTranspose (invariantProjector ρ), hP2.eq] at this
  exact this

end APRAux


namespace APRAux

theorem perm_two_trans {n : ℕ} (a b a' b' : Fin n) (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ τ : Equiv.Perm (Fin n), τ a = a' ∧ τ b = b' := by
  refine ⟨Equiv.swap (Equiv.swap a a' b) b' * Equiv.swap a a', ?_, ?_⟩
  · have h1 : a' ≠ Equiv.swap a a' b := by
      intro h
      have : Equiv.swap a a' a = Equiv.swap a a' b := by rw [Equiv.swap_apply_left]; exact h
      exact hab ((Equiv.swap a a').injective this)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne h1 hab'
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem perm_sum_indep {n : ℕ} {M : Type} [AddCommMonoid M] (g : Fin n → Fin n → M)
    (a b a' b' : Fin n) (hab : a ≠ b) (hab' : a' ≠ b') :
    ∑ σ : Equiv.Perm (Fin n), g (σ a') (σ b') = ∑ σ : Equiv.Perm (Fin n), g (σ a) (σ b) := by
  obtain ⟨τ, h1, h2⟩ := perm_two_trans a b a' b' hab hab'
  rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ => g (σ a) (σ b))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Equiv.Perm.mul_apply, h1, h2]

theorem perm_count {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] (g : Fin n → Fin n → M)
    (a b : Fin n) (hab : a ≠ b) :
    ((n : ℂ) * ((n - 1 : ℕ) : ℂ)) • ∑ σ : Equiv.Perm (Fin n), g (σ a) (σ b) =
      (n.factorial : ℂ) • ∑ i, ∑ j, (if i ≠ j then g i j else 0) := by
  set C := ∑ σ : Equiv.Perm (Fin n), g (σ a) (σ b)
  have key : ∑ a' : Fin n, ∑ b' : Fin n,
      (if a' ≠ b' then ∑ σ : Equiv.Perm (Fin n), g (σ a') (σ b') else 0) =
      ∑ a' : Fin n, ∑ b' : Fin n, (if a' ≠ b' then C else 0) := by
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    split_ifs with h
    · exact perm_sum_indep g a b a' b' hab h
    · rfl
  have lhs : ∑ a' : Fin n, ∑ b' : Fin n, (if a' ≠ b' then C else 0) = (n * (n - 1)) • C := by
    have : ∀ a' : Fin n, ∑ b' : Fin n, (if a' ≠ b' then C else 0) = (n - 1) • C := by
      intro a'
      rw [← Finset.sum_filter, Finset.sum_const]
      congr 1
      rw [Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  have rhs : ∑ a' : Fin n, ∑ b' : Fin n,
      (if a' ≠ b' then ∑ σ : Equiv.Perm (Fin n), g (σ a') (σ b') else 0) =
      n.factorial • ∑ i, ∑ j, (if i ≠ j then g i j else 0) := by
    have h1 : ∀ a' b' : Fin n, (if a' ≠ b' then ∑ σ : Equiv.Perm (Fin n), g (σ a') (σ b') else 0) =
        ∑ σ : Equiv.Perm (Fin n), (if σ a' ≠ σ b' then g (σ a') (σ b') else 0) := by
      intro a' b'
      by_cases h : a' = b'
      · subst h; simp
      · rw [if_pos h]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [if_pos (fun h' => h (σ.injective h'))]
    simp only [h1]
    have h2 : ∀ σ : Equiv.Perm (Fin n), ∑ a' : Fin n, ∑ b' : Fin n,
        (if σ a' ≠ σ b' then g (σ a') (σ b') else 0) = ∑ i, ∑ j, (if i ≠ j then g i j else 0) := by
      intro σ
      rw [← Equiv.sum_comp σ (fun i => ∑ j, (if i ≠ j then g i j else 0))]
      refine Finset.sum_congr rfl fun a' _ => ?_
      exact Equiv.sum_comp σ (fun j => if σ a' ≠ j then g (σ a') j else 0)
    calc ∑ a' : Fin n, ∑ b' : Fin n, ∑ σ : Equiv.Perm (Fin n), (if σ a' ≠ σ b' then g (σ a') (σ b') else 0)
        = ∑ a' : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ b' : Fin n, (if σ a' ≠ σ b' then g (σ a') (σ b') else 0) :=
          Finset.sum_congr rfl (fun a' _ => Finset.sum_comm)
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ a' : Fin n, ∑ b' : Fin n, (if σ a' ≠ σ b' then g (σ a') (σ b') else 0) :=
          Finset.sum_comm
      _ = _ := by simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have e : (n * (n - 1)) • C = n.factorial • ∑ i, ∑ j, (if i ≠ j then g i j else 0) := by
    rw [← lhs, ← key, rhs]
  have c1 : ((n : ℂ) * ((n - 1 : ℕ) : ℂ)) = ((n * (n - 1) : ℕ) : ℂ) := by rw [Nat.cast_mul]
  rw [c1, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, e]


theorem sum_ne_eq_two {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] (g : Fin n → Fin n → M)
    (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, (if i ≠ j then g i j else 0) = (2 : ℂ) • ∑ i, ∑ j, (if i < j then g i j else 0) := by
  have h1 : ∀ i j : Fin n, (if i ≠ j then g i j else 0) =
      (if i < j then g i j else 0) + (if j < i then g j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h.ne, if_pos h, if_neg (not_lt.mpr h.le), add_zero]
    · subst h; simp
    · rw [if_pos h.ne', if_neg (not_lt.mpr h.le), if_pos h, zero_add, hg]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then g j i else 0), two_smul]

theorem allpairs_le_chain_gen {d n : ℕ} (hn : 2 ≤ n) (f : Finset (Fin n) → Matrix (Fin d) (Fin d) ℂ)
    (P : Matrix (Fin d) (Fin d) ℂ) (V : Equiv.Perm (Fin n) → Matrix (Fin d) (Fin d) ℂ)
    (hV : ∀ σ, V σ ∈ unitary (Matrix (Fin d) (Fin d) ℂ))
    (hf : ∀ σ S, V σ * f S * star (V σ) = f (S.map σ.toEmbedding))
    (hP : ∀ σ, V σ * P * star (V σ) = P) :
    opNorm ((2 / ((n : ℂ) * (n - 1 : ℕ))) • ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then f {i, j} else 0) - P) ≤
      opNorm (((n - 1 : ℕ) : ℂ)⁻¹ • ∑ j : Fin (n - 1), f (edgeSupport n j) - P) := by
  set X := ((n - 1 : ℕ) : ℂ)⁻¹ • ∑ j : Fin (n - 1), f (edgeSupport n j) - P with hX
  set g : Fin n → Fin n → Matrix (Fin d) (Fin d) ℂ := fun i j => f {i, j} with hg
  have hgs : ∀ i j, g i j = g j i := fun i j => by simp only [hg, Finset.pair_comm]
  let a : Fin (n - 1) → Fin n := fun j => ⟨j.val, by omega⟩
  let b : Fin (n - 1) → Fin n := fun j => ⟨j.val + 1, by omega⟩
  have hab : ∀ j, a j ≠ b j := fun j => by simp [a, b, Fin.ext_iff]
  have hedge : ∀ σ : Equiv.Perm (Fin n), ∀ j, (edgeSupport n j).map σ.toEmbedding = {σ (a j), σ (b j)} := by
    intro σ j
    simp [edgeSupport, Finset.map_insert, Finset.map_singleton, a, b]
  have hY : ∀ σ : Equiv.Perm (Fin n), V σ * X * star (V σ) =
      ((n - 1 : ℕ) : ℂ)⁻¹ • ∑ j : Fin (n - 1), g (σ (a j)) (σ (b j)) - P := by
    intro σ
    rw [hX, mul_sub, sub_mul, hP, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf, hedge]
  have hn1 : ((n - 1 : ℕ) : ℂ) ≠ 0 := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast (by omega : n - 1 ≠ 0)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hF : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hC : ∀ j : Fin (n - 1), (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), g (σ (a j)) (σ (b j)) =
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ))⁻¹ • ∑ i, ∑ k, (if i ≠ k then g i k else 0) := by
    intro j
    have e := perm_count g (a j) (b j) (hab j)
    have hnn : ((n : ℂ) * ((n - 1 : ℕ) : ℂ)) ≠ 0 := mul_ne_zero hn0 hn1
    calc (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), g (σ (a j)) (σ (b j))
        = (n.factorial : ℂ)⁻¹ • ((n : ℂ) * ((n - 1 : ℕ) : ℂ))⁻¹ •
            (((n : ℂ) * ((n - 1 : ℕ) : ℂ)) • ∑ σ : Equiv.Perm (Fin n), g (σ (a j)) (σ (b j))) := by
          rw [smul_smul ((n : ℂ) * ((n - 1 : ℕ) : ℂ))⁻¹, inv_mul_cancel₀ hnn, one_smul]
      _ = ((n : ℂ) * ((n - 1 : ℕ) : ℂ))⁻¹ • ∑ i, ∑ k, (if i ≠ k then g i k else 0) := by
          rw [e, smul_smul, smul_smul, mul_comm (n.factorial : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hF, mul_one]
  have havg : (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), V σ * X * star (V σ) =
      (2 / ((n : ℂ) * (n - 1 : ℕ))) • ∑ i : Fin n, ∑ j : Fin n, (if i < j then f {i, j} else 0) - P := by
    simp only [hY]
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hF, one_smul,
      ← Finset.smul_sum, smul_comm, Finset.sum_comm, Finset.smul_sum]
    simp only [hC, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, sum_ne_eq_two g hgs, smul_smul]
    congr 2
    field_simp
  have hnorm : ∀ σ, opNorm (V σ * X * star (V σ)) = opNorm X := by
    intro σ
    show ‖V σ * X * star (V σ)‖ = ‖X‖
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hV σ)), CStarRing.norm_mem_unitary_mul _ (hV σ)]
  rw [← havg]
  show ‖(n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), V σ * X * star (V σ)‖ ≤ ‖X‖
  calc ‖(n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), V σ * X * star (V σ)‖
      ≤ ‖(n.factorial : ℂ)⁻¹‖ * ∑ σ : Equiv.Perm (Fin n), ‖V σ * X * star (V σ)‖ := by
        rw [norm_smul]; gcongr; exact norm_sum_le _ _
    _ = ‖X‖ := by
        have : ∀ σ, ‖V σ * X * star (V σ)‖ = ‖X‖ := hnorm
        simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, norm_inv, Complex.norm_natCast]
        field_simp

end APRAux

open APRAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (Cl n)) :
    opNorm (allPairsProjector n localClifford ρ - invariantProjector ρ) ≤
      opNorm (chainProjector n localClifford ρ - invariantProjector ρ) := by
  unfold allPairsProjector chainProjector
  let Wc : Equiv.Perm (Fin n) → Cl n := fun σ => ⟨W σ, W_mem_clifford σ⟩
  exact allpairs_le_chain_gen hn (fun S => subgroupProjector (localClifford S) ρ) (invariantProjector ρ)
    (fun σ => (ρ.hom (Wc σ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) (fun σ => (ρ.hom (Wc σ)).prop)
    (fun σ S => proj_conj _ _ (Wc σ) (fun k => lu_iff σ S k.val) ρ) (fun σ => inv_conj ρ (Wc σ))
