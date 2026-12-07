-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P95.individualZTensorProducts
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:33:49.396211+00:00
-- url     : https://prove2.me/submissions/a4d91f9a-e06b-4e9c-a5ae-32f21a74bc32

import Definitions.hex_ad.hex_c6.Def_QAlgorithms_Papers_Independent_Intake100_P95

open QAlgorithms.Papers.Independent.Intake100.P95
open QAlgorithms.Papers.Independent.Information100.P32 (Op evolution)

/-- The Kronecker product of diagonal one-qubit matrices is diagonal. -/
theorem localRev_kronAll_diagonal {n : ℕ} (f : Fin n → Bool → ℂ) :
    QAlgorithms.kronAll (fun q => Matrix.diagonal (f q)) =
      Matrix.diagonal (fun b : QAlgorithms.Qubits n => ∏ q, f q (b q)) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ z q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- `individualZRotation` as an explicit diagonal matrix. -/
theorem localRev_individualZRotation_eq {n : ℕ} (phi : Fin n → ℝ) :
    individualZRotation phi = Matrix.diagonal (fun b : QAlgorithms.Qubits n =>
      ∏ l, if b l then Complex.exp (Complex.I * (phi l : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi l : ℂ) / 2)) := by
  unfold individualZRotation QAlgorithms.Papers.Independent.Next46.P21.zRotation
    QAlgorithms.Papers.Independent.Next46.P21.zPhase
  exact localRev_kronAll_diagonal _

/-- Conjugation by a diagonal matrix scales entry `(i, j)` by `d i * conj (d j)`. -/
theorem localRev_adj_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (A : Matrix ι ι ℂ) (i j : ι) :
    adjointConjugation (Matrix.diagonal d) A i j = d i * A i j * star (d j) := by
  unfold adjointConjugation
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-- Diagonal entry `b` of `exp(∓ i φ / 2)` times the conjugate of entry `c`. -/
theorem localRev_zfac_mul_star (phi : ℝ) (b c : Bool) :
    (if b then Complex.exp (Complex.I * (phi : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi : ℂ) / 2)) *
      star (if c then Complex.exp (Complex.I * (phi : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi : ℂ) / 2)) =
      Complex.exp (-Complex.I * ((((if b then (-1 / 2 : ℝ) else 1 / 2) -
        (if c then (-1 / 2 : ℝ) else 1 / 2)) * phi : ℝ) : ℂ)) := by
  cases b <;> cases c <;>
    simp only [Bool.false_eq_true, if_true, if_false, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add] <;>
    congr 1 <;> simp [map_mul, map_div₀, Complex.conj_I, map_ofNat] <;> ring

/-- The one-qubit z rotation lies in SU(2). -/
theorem localRev_zRotation_mem (phi : ℝ) :
    QAlgorithms.Papers.Independent.Next46.P21.zRotation phi ∈
      Matrix.specialUnitaryGroup Bool ℂ := by
  unfold QAlgorithms.Papers.Independent.Next46.P21.zRotation
    QAlgorithms.Papers.Independent.Next46.P21.zPhase
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.det_diagonal,
    Fintype.prod_bool]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.diagonal_one]
    congr 1; funext b
    simp only [Pi.star_apply]
    rw [localRev_zfac_mul_star, sub_self, zero_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
  · simp only [if_true, Bool.false_eq_true, if_false]
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero

/-- A one-qubit tensor factor picks up the phase `exp(-i q φ)` of its order `q`. -/
theorem localRev_factor_phase (nu : Fin 4) (phi : ℝ) (b c : Bool) :
    (if b then Complex.exp (Complex.I * (phi : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi : ℂ) / 2)) * tensorFactor nu b c *
      star (if c then Complex.exp (Complex.I * (phi : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi : ℂ) / 2)) =
      Complex.exp (-Complex.I * (((factorOrder nu : ℝ) * phi : ℝ) : ℂ)) * tensorFactor nu b c := by
  rw [mul_right_comm, localRev_zfac_mul_star]
  by_cases h : tensorFactor nu b c = 0
  · rw [h, mul_zero, mul_zero]
  congr 4
  revert h
  fin_cases nu <;> cases b <;> cases c <;>
    simp [tensorFactor, factorOrder, QAlgorithms.pauliX, QAlgorithms.pauliY,
      QAlgorithms.pauliZ] <;> norm_num

/-- Conjugating a tensor monomial by `individualZRotation` multiplies it by `exp(-i Σ q_l φ_l)`. -/
theorem localRev_adj_tensorMonomial {n : ℕ} (nu : Fin n → Fin 4) (phi : Fin n → ℝ) :
    adjointConjugation (individualZRotation phi) (tensorMonomial nu) =
      Complex.exp (-Complex.I * ((∑ l, (factorOrder (nu l) : ℝ) * phi l : ℝ) : ℂ)) •
        tensorMonomial nu := by
  ext i j
  rw [localRev_individualZRotation_eq, localRev_adj_diagonal_apply]
  simp only [tensorMonomial, QAlgorithms.kronAll, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, star_prod]
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun l _ => localRev_factor_phase (nu l) (phi l) (i l) (j l)

/-- `individualZRotation` is the matrix of a local SU(2)^n element. -/
theorem localRev_individualZRotation_local {n : ℕ} (phi : Fin n → ℝ) :
    ∃ K : LocalSU n, localMatrix K = individualZRotation phi :=
  ⟨fun l => ⟨_, localRev_zRotation_mem (phi l)⟩, rfl⟩

/-- `kronAll` is multiplicative. -/
theorem localRev_kronAll_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    QAlgorithms.kronAll A * QAlgorithms.kronAll B = QAlgorithms.kronAll (fun q => A q * B q) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun q x => A q (y q) x * B q x (z q))).symm

/-- `kronAll` commutes with the conjugate transpose. -/
theorem localRev_kronAll_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (QAlgorithms.kronAll A).conjTranspose = QAlgorithms.kronAll (fun q => (A q).conjTranspose) := by
  ext y z
  simp [QAlgorithms.kronAll, Matrix.conjTranspose_apply, star_prod]

/-- The matrix of a local SU(2)^n element is unitary. -/
theorem localRev_localMatrix_mul_conjTranspose {n : ℕ} (K : LocalSU n) :
    localMatrix K * (localMatrix K).conjTranspose = 1 := by
  unfold localMatrix
  rw [localRev_kronAll_conjTranspose, localRev_kronAll_mul]
  have h : ∀ q, (K q : Matrix Bool Bool ℂ) * (K q : Matrix Bool Bool ℂ).conjTranspose =
      Matrix.diagonal (fun _ => 1) := fun q => by
    rw [Matrix.diagonal_one, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (K q).2).1
  simp only [h]
  rw [localRev_kronAll_diagonal]
  simp

/-- A local K with `K H K† = -H` reverses the evolution of `H`. -/
theorem localRev_typeI_of_localAd_neg {n : ℕ} (H : Op (QAlgorithms.Qubits n)) (K : LocalSU n)
    (hK : localAd K H = -H) : TypeI H := by
  refine ⟨K, fun t => ?_⟩
  have hU := localRev_localMatrix_mul_conjTranspose K
  have hinv : (localMatrix K).conjTranspose = (localMatrix K)⁻¹ :=
    (Matrix.inv_eq_right_inv hU).symm
  have hunit : IsUnit (localMatrix K) := ⟨⟨_, _, hU, mul_eq_one_comm.mp hU⟩, rfl⟩
  unfold localAd adjointConjugation evolution at *
  rw [hinv] at hK ⊢
  rw [← Matrix.exp_conj _ _ hunit, Matrix.mul_smul, Matrix.smul_mul, hK, smul_neg, ← neg_smul]
  congr 2
  push_cast; ring

theorem solution {n : ℕ} (hn : 0 < n) :
    (∀ phi : Fin n → ℝ, ∃ K : LocalSU n, localMatrix K = individualZRotation phi) ∧
    (∀ (nu : Fin n → Fin 4) (phi : Fin n → ℝ),
      adjointConjugation (individualZRotation phi) (tensorMonomial nu) =
        Complex.exp (-Complex.I * ((∑ l, (factorOrder (nu l) : ℝ) * phi l : ℝ) : ℂ)) •
          tensorMonomial nu) ∧
    (∀ (m : ℕ) (nu : Fin m → Fin n → Fin 4) (c : Fin m → ℂ)
      (phi : Fin n → ℝ),
      (∀ a, OddPi (∑ l, (factorOrder (nu a l) : ℝ) * phi l)) →
      adjointConjugation (individualZRotation phi) (tensorOperatorSum nu c) = -tensorOperatorSum nu c ∧
      (IsHamiltonian (tensorOperatorSum nu c) → TypeI (tensorOperatorSum nu c))) := by
  refine ⟨localRev_individualZRotation_local, localRev_adj_tensorMonomial, ?_⟩
  intro m nu c phi hodd
  have hneg : adjointConjugation (individualZRotation phi) (tensorOperatorSum nu c) =
      -tensorOperatorSum nu c := by
    unfold tensorOperatorSum adjointConjugation
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    change c a • adjointConjugation _ _ = _
    rw [localRev_adj_tensorMonomial, smul_smul]
    obtain ⟨z, hz⟩ := hodd a
    rw [hz, show -Complex.I * ((((2 * (z : ℝ) + 1) * Real.pi : ℝ)) : ℂ) =
        ((-(2 * z + 1) : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I,
      show (-(2 * z + 1) : ℤ) = 2 * (-z - 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  obtain ⟨K, hK⟩ := localRev_individualZRotation_local phi
  exact ⟨hneg, fun _ => localRev_typeI_of_localAd_neg _ K (by rw [localAd, hK, hneg])⟩
