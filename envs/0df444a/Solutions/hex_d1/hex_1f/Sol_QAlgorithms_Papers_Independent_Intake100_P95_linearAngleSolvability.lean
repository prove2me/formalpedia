-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P95.linearAngleSolvability
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:36:23.11757+00:00
-- url     : https://prove2.me/submissions/1c1a35cb-25a7-4bd1-963f-28cc6907b044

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

/-- If every row of the order matrix applied to `phi` is an odd multiple of `π`, the
individual z rotation reverses the tensor operator sum. -/
theorem localRev_adj_tensorOperatorSum_neg {n m : ℕ} (nu : Fin m → Fin n → Fin 4) (c : Fin m → ℂ)
    (phi : Fin n → ℝ) (hodd : ∀ a, OddPi (∑ l, (factorOrder (nu a l) : ℝ) * phi l)) :
    adjointConjugation (individualZRotation phi) (tensorOperatorSum nu c) =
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

/-- An angle vector solving the sign system `±π` reverses the tensor operator sum. -/
theorem localRev_of_mulVec_eq {n m : ℕ} (nu : Fin m → Fin n → Fin 4) (c : Fin m → ℂ)
    (signs : Fin m → Bool) (phi : Fin n → ℝ)
    (hphi : (orderMatrix nu).mulVec phi = fun a => if signs a then Real.pi else -Real.pi) :
    adjointConjugation (individualZRotation phi) (tensorOperatorSum nu c) =
      -tensorOperatorSum nu c := by
  refine localRev_adj_tensorOperatorSum_neg nu c phi fun a => ?_
  have h := congrFun hphi a
  simp only [Matrix.mulVec, dotProduct, orderMatrix] at h
  rw [h]
  cases signs a
  · exact ⟨-1, by simp; ring⟩
  · exact ⟨0, by simp⟩

theorem solution {n : ℕ} (_hn : 0 < n) :
    (∀ (m : ℕ) (nu : Fin m → Fin n → Fin 4) (c : Fin m → ℂ)
      (signs : Fin m → Bool),
      (fun a => if signs a then Real.pi else -Real.pi) ∈
        Set.range (orderMatrix nu).mulVec →
      ∃ phi : Fin n → ℝ,
        (orderMatrix nu).mulVec phi = (fun a => if signs a then Real.pi else -Real.pi) ∧
        adjointConjugation (individualZRotation phi) (tensorOperatorSum nu c) = -tensorOperatorSum nu c) ∧
    (∀ (nu : Fin n → Fin n → Fin 4) (c : Fin n → ℂ),
      (orderMatrix nu).det ≠ 0 → ∀ signs : Fin n → Bool,
      ∃ phi : Fin n → ℝ,
        (orderMatrix nu).mulVec phi = (fun a => if signs a then Real.pi else -Real.pi) ∧
        adjointConjugation (individualZRotation phi) (tensorOperatorSum nu c) = -tensorOperatorSum nu c) := by
  refine ⟨fun m nu c signs ⟨phi, hphi⟩ => ⟨phi, hphi, localRev_of_mulVec_eq nu c signs phi hphi⟩,
    fun nu c hdet signs => ?_⟩
  have hphi : (orderMatrix nu).mulVec ((orderMatrix nu)⁻¹.mulVec
      (fun a => if signs a then Real.pi else -Real.pi)) =
      fun a => if signs a then Real.pi else -Real.pi := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  exact ⟨_, hphi, localRev_of_mulVec_eq nu c signs _ hphi⟩
