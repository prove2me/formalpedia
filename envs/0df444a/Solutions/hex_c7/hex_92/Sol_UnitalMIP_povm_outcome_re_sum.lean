-- Prove2me | solution 1 for UnitalMIP.povm_outcome_re_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T10:45:40.171595+00:00
-- url     : https://prove2.me/submissions/a1055513-6664-4f04-a14e-caccc48b52ff

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace UnitalMIP

/-- The real part of `Tr (Mρ)` is nonnegative when both matrices are positive semidefinite. -/
lemma trace_mul_re_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M ρ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (Matrix.trace (M * ρ)).re := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hpos : 0 ≤ Matrix.trace (R * M * Rᴴ) :=
    (hM.mul_mul_conjTranspose_same R).trace_nonneg
  have heq : Matrix.trace (R * M * Rᴴ) = Matrix.trace (M * (star R * R)) := by
    rw [Matrix.star_eq_conjTranspose]
    rw [Matrix.trace_mul_cycle R M Rᴴ, Matrix.trace_mul_comm]
  rw [heq] at hpos
  exact (Complex.nonneg_iff.mp hpos).1

/-- Outcome probabilities of POVMs measured on a positive operator are nonnegative. -/
lemma povm_outcome_re_nonneg {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : ρ.PosSemidef)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB)
    (x : X) (y : Y) (a : A) (b : B) :
    0 ≤ (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re := by
  apply trace_mul_re_nonneg_of_posSemidef _ hρ
  simpa [povmMats] using ((SA x).nonneg a).kronecker ((SB y).nonneg b).transpose


/-- The POVM elements on the two tensor factors sum to the identity on the joint space. -/
lemma povm_kronecker_sum {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) (x : X) (y : Y) :
    ∑ a, ∑ b, Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ = 1 := by
  have hSA : ∑ a, povmMats SA x a = 1 := by
    simpa [povmMats] using congrArg (fun M : selfAdjoint (Matrix dA dA ℂ) =>
      (M : Matrix dA dA ℂ)) (SA x).normalized
  have hSB₀ : ∑ b, povmMats SB y b = 1 := by
    simpa [povmMats] using congrArg (fun M : selfAdjoint (Matrix dB dB ℂ) =>
      (M : Matrix dB dB ℂ)) (SB y).normalized
  have hSB : ∑ b, (povmMats SB y b)ᵀ = 1 := by
    rw [← Matrix.transpose_sum, hSB₀, Matrix.transpose_one]
  calc
    ∑ a, ∑ b, Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ =
        ∑ a, Matrix.kronecker (povmMats SA x a) (∑ b, (povmMats SB y b)ᵀ) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (map_sum (Matrix.kroneckerBilinear (R := ℂ) (povmMats SA x a))
        (fun b => (povmMats SB y b)ᵀ) Finset.univ).symm
    _ = Matrix.kronecker (∑ a, povmMats SA x a) (∑ b, (povmMats SB y b)ᵀ) := by
      exact (LinearMap.map_sum₂ (Matrix.kroneckerBilinear (R := ℂ)) Finset.univ
        (fun a => povmMats SA x a) (∑ b, (povmMats SB y b)ᵀ)).symm
    _ = 1 := by
      rw [hSA, hSB]
      change (1 : Matrix dA dA ℂ) ⊗ₖ (1 : Matrix dB dB ℂ) = 1
      exact Matrix.one_kronecker_one

/-- For a density operator, a pair of POVMs gives outcome weights summing to one. -/
lemma povm_outcome_re_sum {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) (x : X) (y : Y) :
    ∑ a, ∑ b, (Matrix.trace
      (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re = 1 := by
  calc
    ∑ a, ∑ b, (Matrix.trace
        (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re =
        (∑ a, ∑ b, Matrix.trace
          (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re := by
            simp only [Complex.re_sum]
    _ = (Matrix.trace (∑ a, ∑ b,
          Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re := by
            simp only [Matrix.trace_sum]
    _ = (Matrix.trace ((∑ a, ∑ b,
          Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ) * ρ)).re := by
            simp only [Matrix.sum_mul]
    _ = (Matrix.trace ((1 : Matrix (dA × dB) (dA × dB) ℂ) * ρ)).re := by
            rw [povm_kronecker_sum SA SB x y]
    _ = 1 := by rw [one_mul, hρ.2]; rfl


/-- Every finite-dimensional POVM strategy has nonnegative value on a density operator. -/
theorem val_nonneg {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (G : MIPRE.Game X Y A B) {ρ : Matrix (dA × dB) (dA × dB) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) :
    0 ≤ val G ρ (povmMats SA) (povmMats SB) := by
  unfold val
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg
    (mul_nonneg (G.μ_nonneg x y) (by split <;> norm_num))
    (povm_outcome_re_nonneg hρ.1 SA SB x y a b)

/-- Every finite-dimensional POVM strategy has value at most one on a density operator. -/
theorem val_le_one {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (G : MIPRE.Game X Y A B) {ρ : Matrix (dA × dB) (dA × dB) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) :
    val G ρ (povmMats SA) (povmMats SB) ≤ 1 := by
  calc
    val G ρ (povmMats SA) (povmMats SB) ≤
        ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y *
          (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re := by
      unfold val
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      have hq := povm_outcome_re_nonneg hρ.1 SA SB x y a b
      have hμq : 0 ≤ G.μ x y *
          (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re :=
        mul_nonneg (G.μ_nonneg x y) hq
      calc
        G.μ x y * (if G.D x y a b then 1 else 0) *
            (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re =
            (if G.D x y a b then 1 else 0) * (G.μ x y *
              (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re) := by ring
        _ ≤ 1 * (G.μ x y *
              (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re) := by
          apply mul_le_mul_of_nonneg_right _ hμq
          split <;> norm_num
        _ = G.μ x y *
              (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re := one_mul _
    _ = ∑ x, ∑ y, G.μ x y * (∑ a, ∑ b,
          (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re) := by
      simp only [Finset.mul_sum]
    _ = ∑ x, ∑ y, G.μ x y := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [povm_outcome_re_sum hρ SA SB x y, mul_one]
    _ = 1 := G.μ_sum_one

/-- Enlarging the decision predicate increases every fixed strategy's value. -/
theorem val_mono {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (G H : MIPRE.Game X Y A B) {ρ : Matrix (dA × dB) (dA × dB) ℂ}
    (hρ : ρ.PosSemidef)
    (hμ : ∀ x y, G.μ x y = H.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → H.D x y a b = true)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) :
    val G ρ (povmMats SA) (povmMats SB) ≤ val H ρ (povmMats SA) (povmMats SB) := by
  unfold val
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  rw [← hμ x y]
  cases hG : G.D x y a b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul]
      exact mul_nonneg
        (mul_nonneg (G.μ_nonneg x y) (by split <;> norm_num))
        (povm_outcome_re_nonneg hρ SA SB x y a b)
  | true =>
      have hH : H.D x y a b = true := hD x y a b hG
      simp [hH]

/-- The maximally entangled operator on a nonempty finite type is positive semidefinite. -/
lemma maxEnt_posSemidef (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (maxEnt ι).PosSemidef := by
  classical
  let v : ι × ι → ℂ := fun p => if p.1 = p.2 then
    ((Real.sqrt ((Fintype.card ι : ℝ)⁻¹) : ℝ) : ℂ) else 0
  let col : Matrix (ι × ι) Unit ℂ := fun p _ => v p
  have hsqrt : (((Real.sqrt ((Fintype.card ι : ℝ)⁻¹) : ℝ) : ℂ) *
      (starRingEnd ℂ) (((Real.sqrt ((Fintype.card ι : ℝ)⁻¹) : ℝ) : ℂ))) =
      (Fintype.card ι : ℂ)⁻¹ := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)]
    simp
  have hv : maxEnt ι = col * colᴴ := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    rw [Matrix.mul_apply]
    by_cases hi : i = j
    · subst j
      by_cases hj : i' = j'
      · subst j'
        simpa [maxEnt, col, v, Matrix.conjTranspose, Matrix.transpose] using hsqrt.symm
      · simp [maxEnt, col, v, Matrix.conjTranspose, Matrix.transpose, hj]
    · by_cases hj : i' = j' <;>
        simp [maxEnt, col, v, Matrix.conjTranspose, Matrix.transpose, hi, hj]
  rw [hv]
  exact Matrix.posSemidef_self_mul_conjTranspose col

/-- The maximally entangled operator on a nonempty finite type is a density matrix. -/
lemma maxEnt_isDensityMatrix (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    QAlgorithms.IsDensityMatrix (maxEnt ι) := by
  refine ⟨maxEnt_posSemidef ι, ?_⟩
  rw [Matrix.trace]
  simp [maxEnt, Matrix.diag, Fintype.sum_prod_type]


/-- The finite-dimensional entangled value is nonnegative. -/
theorem omegaStar_nonneg {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : 0 ≤ omegaStar G := by
  apply Real.sSup_nonneg
  rintro v ⟨dA, dB, ρ, SA, SB, hρ, rfl⟩
  exact val_nonneg G hρ SA SB

/-- The finite-dimensional entangled value is at most one. -/
theorem omegaStar_le_one {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : omegaStar G ≤ 1 := by
  unfold omegaStar
  apply Real.sSup_le _ zero_le_one
  rintro v ⟨dA, dB, ρ, SA, SB, hρ, rfl⟩
  exact val_le_one G hρ SA SB

/-- The strategy values defining `omegaStar` are bounded above by one. -/
theorem omegaStar_bddAbove {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) :
    BddAbove {v : ℝ | ∃ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (SA : X → MIPRE.POVM A (Fin dA)) (SB : Y → MIPRE.POVM B (Fin dB)),
      QAlgorithms.IsDensityMatrix ρ ∧ v = val G ρ (povmMats SA) (povmMats SB)} := by
  refine ⟨1, ?_⟩
  rintro v ⟨dA, dB, ρ, SA, SB, hρ, rfl⟩
  exact val_le_one G hρ SA SB

/-- Every admissible finite-dimensional strategy value is below `omegaStar`. -/
theorem val_le_omegaStar {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) (dA dB : ℕ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (SA : X → MIPRE.POVM A (Fin dA)) (SB : Y → MIPRE.POVM B (Fin dB))
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    val G ρ (povmMats SA) (povmMats SB) ≤ omegaStar G := by
  apply le_csSup (omegaStar_bddAbove G)
  exact ⟨dA, dB, ρ, SA, SB, hρ, rfl⟩

/-- The finite-EPR value is nonnegative. -/
theorem eprValue_nonneg {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : 0 ≤ eprValue G := by
  apply Real.sSup_nonneg
  rintro v ⟨m, SA, SB, rfl⟩
  exact val_nonneg G (maxEnt_isDensityMatrix (Fin m → Fin 2)) SA SB

/-- The finite-EPR value is at most one. -/
theorem eprValue_le_one {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : eprValue G ≤ 1 := by
  unfold eprValue
  apply Real.sSup_le _ zero_le_one
  rintro v ⟨m, SA, SB, rfl⟩
  exact val_le_one G (maxEnt_isDensityMatrix (Fin m → Fin 2)) SA SB

/-- The strategy values defining `eprValue` are bounded above by one. -/
theorem eprValue_bddAbove {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) :
    BddAbove {v : ℝ | ∃ (m : ℕ) (SA : X → MIPRE.POVM A (Fin m → Fin 2))
      (SB : Y → MIPRE.POVM B (Fin m → Fin 2)),
      v = val G (maxEnt (Fin m → Fin 2)) (povmMats SA) (povmMats SB)} := by
  refine ⟨1, ?_⟩
  rintro v ⟨m, SA, SB, rfl⟩
  exact val_le_one G (maxEnt_isDensityMatrix (Fin m → Fin 2)) SA SB

/-- Enlarging the decision predicate increases the finite-dimensional entangled value. -/
theorem omegaStar_mono {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G H : MIPRE.Game X Y A B)
    (hμ : ∀ x y, G.μ x y = H.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → H.D x y a b = true) :
    omegaStar G ≤ omegaStar H := by
  unfold omegaStar
  apply Real.sSup_le _ (omegaStar_nonneg H)
  rintro v ⟨dA, dB, ρ, SA, SB, hρ, rfl⟩
  calc
    val G ρ (povmMats SA) (povmMats SB) ≤ val H ρ (povmMats SA) (povmMats SB) :=
      val_mono G H hρ.1 hμ hD SA SB
    _ ≤ omegaStar H := val_le_omegaStar H dA dB ρ SA SB hρ

/-- Enlarging the decision predicate increases the finite-EPR value. -/
theorem eprValue_mono {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G H : MIPRE.Game X Y A B)
    (hμ : ∀ x y, G.μ x y = H.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → H.D x y a b = true) :
    eprValue G ≤ eprValue H := by
  unfold eprValue
  apply Real.sSup_le _ (eprValue_nonneg H)
  rintro v ⟨m, SA, SB, rfl⟩
  let hρ := maxEnt_isDensityMatrix (Fin m → Fin 2)
  calc
    val G (maxEnt (Fin m → Fin 2)) (povmMats SA) (povmMats SB) ≤
        val H (maxEnt (Fin m → Fin 2)) (povmMats SA) (povmMats SB) :=
      val_mono G H hρ.1 hμ hD SA SB
    _ ≤ eprValue H := by
      apply le_csSup (eprValue_bddAbove H)
      exact ⟨m, SA, SB, rfl⟩

/-- Reindex the Hilbert-space basis of a POVM along an equivalence. -/
def povmReindex {A d d' : Type} [Fintype A] [Fintype d] [DecidableEq d]
    [Fintype d'] [DecidableEq d'] (e : d ≃ d') (P : MIPRE.POVM A d) :
    MIPRE.POVM A d' where
  mats a := ⟨Matrix.reindex e e (P.mats a : Matrix d d ℂ), by
    change (Matrix.reindex e e (P.mats a : Matrix d d ℂ))ᴴ = _
    rw [Matrix.conjTranspose_reindex]
    have hP := (P.mats a).property
    change (P.mats a : Matrix d d ℂ)ᴴ = (P.mats a : Matrix d d ℂ) at hP
    rw [hP]⟩
  nonneg a := by
    have h := P.nonneg a
    change (0 : Matrix d d ℂ) ≤ (P.mats a : Matrix d d ℂ) at h
    rw [Matrix.le_iff, sub_zero] at h
    have hr : (Matrix.reindex e e (P.mats a : Matrix d d ℂ)).PosSemidef := by
      simpa [Matrix.reindex_apply] using h.submatrix (fun i => e.symm i)
    exact Subtype.coe_le_coe.mp hr.nonneg
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ a, Matrix.reindex e e (P.mats a : Matrix d d ℂ) = 1
    change ∑ a, (Matrix.reindexAlgEquiv ℂ ℂ e) (P.mats a : Matrix d d ℂ) = 1
    rw [← map_sum]
    have h : ∑ a, (P.mats a : Matrix d d ℂ) = 1 := by
      simpa using congrArg (fun M : selfAdjoint (Matrix d d ℂ) =>
        (M : Matrix d d ℂ)) P.normalized
    rw [h, map_one]


/-- Trace is invariant under a simultaneous basis reindexing. -/
lemma trace_reindex_eq {d d' : Type} [Fintype d] [Fintype d']
    (e : d ≃ d') (M : Matrix d d ℂ) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simpa [Matrix.trace, Matrix.diag] using
    (Equiv.sum_comp e.symm (fun i => M i i))

/-- Reindexing both Hilbert spaces preserves every POVM strategy's game value. -/
theorem val_reindex {X Y A B dA dB dA' dB' : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA'] [DecidableEq dA'] [Fintype dB'] [DecidableEq dB']
    (eA : dA ≃ dA') (eB : dB ≃ dB') (G : MIPRE.Game X Y A B)
    (ρ : Matrix (dA × dB) (dA × dB) ℂ)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) :
    val G (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ)
        (povmMats (fun x => povmReindex eA (SA x)))
        (povmMats (fun y => povmReindex eB (SB y))) =
      val G ρ (povmMats SA) (povmMats SB) := by
  classical
  unfold val
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  simp only [povmMats, povmReindex]
  have hT : (Matrix.reindex eB eB (((SB y).mats b : Matrix dB dB ℂ)))ᵀ =
      Matrix.reindex eB eB (((SB y).mats b : Matrix dB dB ℂ))ᵀ := by
    ext i j
    rfl
  rw [hT]
  have hK : Matrix.kronecker
      (Matrix.reindex eA eA (((SA x).mats a : Matrix dA dA ℂ)))
      (Matrix.reindex eB eB (((SB y).mats b : Matrix dB dB ℂ))ᵀ) =
      Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB)
        (Matrix.kronecker (((SA x).mats a : Matrix dA dA ℂ)) (((SB y).mats b : Matrix dB dB ℂ))ᵀ) := by
    exact Matrix.kroneckerMap_reindex (fun u v : ℂ => u * v) eA eA eB eB _ _
  rw [hK]
  have hM : Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB)
        (((SA x).mats a : Matrix dA dA ℂ).kronecker ((SB y).mats b : Matrix dB dB ℂ)ᵀ) *
      Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ =
      Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB)
        (((SA x).mats a : Matrix dA dA ℂ).kronecker ((SB y).mats b : Matrix dB dB ℂ)ᵀ * ρ) := by
    exact (map_mul (Matrix.reindexAlgEquiv ℂ ℂ (eA.prodCongr eB))
      (((SA x).mats a : Matrix dA dA ℂ).kronecker ((SB y).mats b : Matrix dB dB ℂ)ᵀ) ρ).symm
  change (Matrix.trace
    (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB)
      (((SA x).mats a : Matrix dA dA ℂ).kronecker ((SB y).mats b : Matrix dB dB ℂ)ᵀ) *
     Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ)).re = _
  rw [hM, trace_reindex_eq]


/-- The maximally entangled operator is invariant under basis reindexing. -/
theorem reindex_maxEnt {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') :
    Matrix.reindex (e.prodCongr e) (e.prodCongr e) (maxEnt ι) = maxEnt ι' := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [maxEnt, Matrix.reindex_apply, Fintype.card_congr e]


/-- Finitely many EPR pairs are a special case of an arbitrary finite-dimensional state. -/
theorem eprValue_le_omegaStar {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : eprValue G ≤ omegaStar G := by
  unfold eprValue
  apply Real.sSup_le _ (omegaStar_nonneg G)
  rintro v ⟨m, SA, SB, rfl⟩
  let d := Fintype.card (Fin m → Fin 2)
  let e : (Fin m → Fin 2) ≃ Fin d := Fintype.equivFin _
  let _ : Nonempty (Fin d) := ⟨e (Classical.choice inferInstance)⟩
  let ρ := Matrix.reindex (e.prodCongr e) (e.prodCongr e) (maxEnt (Fin m → Fin 2))
  let SA' : X → MIPRE.POVM A (Fin d) := fun x => povmReindex e (SA x)
  let SB' : Y → MIPRE.POVM B (Fin d) := fun y => povmReindex e (SB y)
  have hρ : QAlgorithms.IsDensityMatrix ρ := by
    have hstate : ρ = maxEnt (Fin d) := reindex_maxEnt e
    rw [hstate]
    exact maxEnt_isDensityMatrix (Fin d)
  calc
    val G (maxEnt (Fin m → Fin 2)) (povmMats SA) (povmMats SB) =
        val G ρ (povmMats SA') (povmMats SB') := by
      exact (val_reindex e e G (maxEnt (Fin m → Fin 2)) SA SB).symm
    _ ≤ omegaStar G := val_le_omegaStar G d d ρ SA' SB' hρ

end UnitalMIP


open UnitalMIP

theorem solution {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) (x : X) (y : Y) : ∑ a, ∑ b, (Matrix.trace
      (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re = 1 :=
  UnitalMIP.povm_outcome_re_sum hρ SA SB x y
