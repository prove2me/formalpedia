-- Prove2me | solution 1 for QRepeaterBench.Dephasing.eq_93
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:02:21.050947+00:00
-- url     : https://prove2.me/submissions/5db4266a-2928-41b4-8cbc-d4af469cd8be

import Mathlib
import Definitions.hex_54.hex_ab.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal

open QRepeaterBench.Dephasing

namespace P2M_d2e9e0c7

noncomputable def zz (d : ℕ) (p : ℝ) (m j : Fin d) : ℂ :=
  ((Real.sqrt (weight d p m) : ℝ) : ℂ) * (omega d ^ (j : ℕ)) ^ (m : ℕ)

lemma krausOp_eq (d : ℕ) (p : ℝ) (m : Fin d) :
    krausOp d p m = Matrix.diagonal (zz d p m) := by
  unfold krausOp Zop
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_smul]
  rfl

lemma dephasing_apply (d : ℕ) (p : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    dephasing d p X a b = X a b * ∑ m, zz d p m a * star (zz d p m b) := by
  unfold dephasing QAlgorithms.krausApply
  simp only [krausOp_eq, Matrix.sum_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Finset.mul_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro m _
  ring

lemma omega_norm (d : ℕ) : ‖omega d‖ = 1 := by
  unfold omega
  have : 2 * Real.pi * Complex.I / (d : ℂ) = ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma weight_nonneg (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : Fin d) :
    0 ≤ weight d p m := by
  unfold weight
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma weight_sum (d : ℕ) (hd : 1 ≤ d) (p : ℝ) : ∑ m, weight d p m = 1 := by
  unfold weight
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun m => ((n + 1 - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (n + 1 - 1 - m))]
  simp only [Nat.add_sub_cancel]
  have := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at this
  refine Eq.trans ?_ this.symm
  apply Finset.sum_congr rfl
  intro m _
  ring

lemma zz_mul_star (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m j : Fin d) :
    zz d p m j * star (zz d p m j) = (weight d p m : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold zz
  rw [norm_mul, norm_pow, norm_pow, omega_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [one_pow, mul_one]
  rw [Real.sq_sqrt (weight_nonneg d p hp0 hp1 m)]

lemma sum_zz (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin d) :
    ∑ m, zz d p m j * star (zz d p m j) = 1 := by
  simp_rw [zz_mul_star d p hp0 hp1]
  rw [← Complex.ofReal_sum, weight_sum d hd p, Complex.ofReal_one]

lemma dephasing_single (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin d) :
    dephasing d p (Matrix.single i i 1) = Matrix.single i i 1 := by
  ext a b
  rw [dephasing_apply]
  by_cases h : i = a ∧ i = b
  · obtain ⟨rfl, rfl⟩ := h
    rw [sum_zz d hd p hp0 hp1, mul_one]
  · simp [h]

lemma sigmaTilde_eq (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sigmaTilde d p =
      Matrix.diagonal (fun a : Fin d × Fin d => if a.1 = a.2 then (d : ℂ)⁻¹ else 0) := by
  unfold sigmaTilde
  simp_rw [dephasing_single d hd p hp0 hp1]
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single a2]
  · split_ifs <;> grind
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma choi_apply (d : ℕ) (p : ℝ) (a1 a2 b1 b2 : Fin d) :
    choi d (dephasing d p) (a1, a2) (b1, b2) =
      (if a1 = a2 ∧ b1 = b2 then (d : ℂ)⁻¹ else 0) * ∑ m, zz d p m a2 * star (zz d p m b2) := by
  unfold choi QAlgorithms.idTensorSuperop
  rw [Matrix.of_apply, dephasing_apply]
  simp [QAlgorithms.Papers.Independent.Information100.P54.maximallyEntangledProjector]

end P2M_d2e9e0c7

open P2M_d2e9e0c7 in
theorem solution (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : LinearMap.ker (sigmaTilde d p).mulVecLin ≤ LinearMap.ker (choi d (dephasing d p)).mulVecLin ∧ (choi d (dephasing d p) * cfc (Real.logb 2) (sigmaTilde d p)).trace.re = -Real.logb 2 (d : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [sigmaTilde_eq d hd1 p hp0 hp1]
  constructor
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hv' : ∀ a : Fin d, v (a, a) = 0 := by
      intro a
      have := congrFun hv (a, a)
      simp [Matrix.mulVec_diagonal] at this
      exact this.resolve_left (by omega)
    funext ⟨a1, a2⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    rintro ⟨b1, b2⟩ _
    rw [choi_apply]
    by_cases h : b1 = b2
    · subst h; rw [hv']; ring
    · simp [h]
  · set D := Matrix.diagonal (fun a : Fin d × Fin d => if a.1 = a.2 then (d : ℂ)⁻¹ else 0)
      with hD
    have hsa : IsSelfAdjoint D := by
      rw [hD, IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      funext a
      simp only [Pi.star_apply]
      split_ifs <;> simp
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hcfc : cfc (Real.logb 2) D = (-(Real.logb 2 d) * d : ℝ) • D := by
      rw [← cfc_const_mul_id (R := ℝ) _ D hsa]
      apply cfc_congr
      intro x hx
      rw [← spectrum.algebraMap_mem_iff ℂ, hD, spectrum_diagonal] at hx
      obtain ⟨a, ha⟩ := hx
      simp only at ha
      split_ifs at ha with h
      · have hx : x = (d : ℝ)⁻¹ := by
          have : ((x : ℝ) : ℂ) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
            rw [← Complex.coe_algebraMap, ← ha]; push_cast; rfl
          exact_mod_cast this
        rw [hx, Real.logb_inv]
        field_simp
      · have hx : x = 0 := by
          have : ((x : ℝ) : ℂ) = 0 := by rw [← Complex.coe_algebraMap, ← ha]
          exact_mod_cast this
        rw [hx]; simp
    have htr : (choi d (dephasing d p) * D).trace = (d : ℂ)⁻¹ := by
      rw [Matrix.trace, hD]
      simp only [Matrix.diag, Matrix.mul_diagonal, Fintype.sum_prod_type, choi_apply,
        sum_zz d hd1 p hp0 hp1]
      simp
      field_simp
    rw [hcfc, Matrix.mul_smul, Matrix.trace_smul, htr, Complex.smul_re]
    have hre : ((d : ℂ)⁻¹).re = (d : ℝ)⁻¹ := by
      rw [show (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [smul_eq_mul, hre]
    field_simp
