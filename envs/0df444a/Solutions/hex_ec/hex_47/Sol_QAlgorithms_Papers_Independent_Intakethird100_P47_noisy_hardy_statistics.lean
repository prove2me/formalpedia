-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P47.noisy_hardy_statistics
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:53:12.366612+00:00
-- url     : https://prove2.me/submissions/a904a021-a2e4-4a3b-847b-45243bd62544

import Mathlib
import Definitions.hex_01.hex_d8.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P47
open scoped ComplexConjugate BigOperators ComplexOrder

namespace HardySuccessAux

theorem inner_eq_sum (u v : EuclideanSpace ℂ (Bool × Bool)) :
    inner ℂ u v = ∑ i, conj (u i) * v i := by
  simp [PiLp.inner_apply, mul_comm]

theorem inner_phi3 (d : HardyParameters) (v : EuclideanSpace ℂ (Bool × Bool)) :
    inner ℂ v (hardyPhi d 3) = conj (v (false, false)) := by
  rw [inner_eq_sum]
  simp [hardyPhi, tensorVec, ket, Fintype.sum_prod_type]

theorem phi0_apply (d : HardyParameters) (i j : Bool) :
    hardyPhi d 0 (i, j) =
      (if i then -conj (d.alpha false) else conj (d.beta false)) *
      (if j then -conj (d.alpha true) else conj (d.beta true)) := by
  cases i <;> cases j <;> simp [hardyPhi, tensorVec, localKet, ket]

theorem phi1_apply (d : HardyParameters) (i j : Bool) :
    hardyPhi d 1 (i, j) = (if i then 0 else 1) * (if j then d.beta true else d.alpha true) := by
  cases i <;> cases j <;> simp [hardyPhi, tensorVec, localKet, ket]

theorem phi2_apply (d : HardyParameters) (i j : Bool) :
    hardyPhi d 2 (i, j) = (if i then d.beta false else d.alpha false) * (if j then 0 else 1) := by
  cases i <;> cases j <;> simp [hardyPhi, tensorVec, localKet, ket]

theorem inner_phi01 (d : HardyParameters) : inner ℂ (hardyPhi d 0) (hardyPhi d 1) = 0 := by
  rw [inner_eq_sum]
  simp [Fintype.sum_prod_type, phi0_apply, phi1_apply]
  ring

theorem inner_phi02 (d : HardyParameters) : inner ℂ (hardyPhi d 0) (hardyPhi d 2) = 0 := by
  rw [inner_eq_sum]
  simp [Fintype.sum_prod_type, phi0_apply, phi2_apply]
  ring

theorem inner_phi12 (d : HardyParameters) :
    inner ℂ (hardyPhi d 1) (hardyPhi d 2) = conj (d.alpha true) * d.alpha false := by
  rw [inner_eq_sum]
  simp [Fintype.sum_prod_type, phi1_apply, phi2_apply]

theorem v1_eq (d : HardyParameters) : gsStep [hardyPhi d 0] (hardyPhi d 1) = hardyPhi d 1 := by
  simp [gsStep, gsDenominatorSq, gsResidual, inner_phi01]

theorem den2_eq (d : HardyParameters) :
    gsDenominatorSq [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) =
      1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 := by
  simp [gsDenominatorSq, inner_phi02, inner_phi12, mul_pow]
  ring

theorem v2_ff (d : HardyParameters) :
    gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) (false, false) =
      ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ *
        (d.alpha false * (1 - ((‖d.alpha true‖ ^ 2 : ℝ) : ℂ))) := by
  rw [gsStep, den2_eq]
  simp [gsResidual, inner_phi02, inner_phi12, phi1_apply, phi2_apply]
  left
  rw [← Complex.mul_conj', mul_comm (d.alpha true)]
  ring

theorem step3_ff (d : HardyParameters) (v2 : EuclideanSpace ℂ (Bool × Bool))
    (h : 0 < gsDenominatorSq [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3)) :
    ‖gsStep [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) (false, false)‖ ^ 2 =
      gsDenominatorSq [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) := by
  set D := gsDenominatorSq [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) with hD
  have hres : gsResidual [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) (false, false) =
      (D : ℂ) := by
    rw [hD]
    have h3 : hardyPhi d 3 (false, false) = 1 := by simp [hardyPhi, tensorVec, ket]
    simp only [gsResidual, gsDenominatorSq, inner_phi3, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, h3, add_zero, Complex.conj_mul', Complex.norm_conj]
    push_cast
    ring
  rw [gsStep, ← hD]
  simp only [PiLp.smul_apply, smul_eq_mul, hres, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h, abs_of_pos (Real.sqrt_pos.2 h)]
  rw [mul_pow, inv_pow, Real.sq_sqrt h.le]
  field_simp

theorem psiH_eq (d : HardyParameters) :
    psiH d = gsStep [hardyPhi d 0, hardyPhi d 1,
      gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3) := by
  simp [psiH, hardyGS, v1_eq]

theorem behavior_ff (d : HardyParameters) (psi : EuclideanSpace ℂ (Bool × Bool)) :
    hardyBehavior d (pureDensity psi) false false false false = ‖psi (false, false)‖ ^ 2 := by
  simp [hardyBehavior, effectProb, pureDensity, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, tensorVec, localKet, ket]
  rw [Complex.sq_norm, Complex.normSq_apply]

theorem den3_eq (d : HardyParameters) :
    gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
      gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3) =
      (‖d.alpha false * d.alpha true‖ ^ 2 * ‖d.beta false * d.beta true‖ ^ 2) /
        (1 - ‖d.alpha false * d.alpha true‖ ^ 2) := by
  have hx := d.normalized false
  have hy := d.normalized true
  have h0 := d.alpha_pos false
  have h1 := d.alpha_pos true
  have h0' := d.alpha_lt_one false
  have h1' := d.alpha_lt_one true
  have hxy : 0 < 1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 := by nlinarith
  simp only [gsDenominatorSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    inner_phi3, Complex.norm_conj, v2_ff, phi0_apply, phi1_apply]
  have e1 : (1 : ℂ) - ((‖d.alpha true‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖d.alpha true‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  simp only [Bool.false_eq_true, if_false, one_mul, norm_mul, Complex.norm_conj, norm_inv, e1,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hxy), add_zero]
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hxy.le, mul_pow, sq_abs]
  have hb : ‖d.beta false‖ ^ 2 = 1 - ‖d.alpha false‖ ^ 2 := by linarith
  have he : ‖d.beta true‖ ^ 2 = 1 - ‖d.alpha true‖ ^ 2 := by linarith
  simp only [mul_pow, hb, he]
  field_simp
  ring

end HardySuccessAux

namespace NoisyHardyAux
open HardySuccessAux

abbrev V := EuclideanSpace ℂ (Bool × Bool)

theorem res2_orth (u0 u1 v : V) (h00 : ‖u0‖ = 1) (h11 : ‖u1‖ = 1)
    (h01 : inner ℂ u0 u1 = 0) :
    inner ℂ u0 (gsResidual [u0, u1] v) = 0 ∧ inner ℂ u1 (gsResidual [u0, u1] v) = 0 := by
  have h10 : inner ℂ u1 u0 = 0 := inner_eq_zero_symm.1 h01
  constructor <;>
  simp [gsResidual, inner_sub_right, inner_add_right, inner_smul_right, h00, h11, h01, h10]

theorem res3_orth (u0 u1 u2 v : V) (h00 : ‖u0‖ = 1) (h11 : ‖u1‖ = 1) (h22 : ‖u2‖ = 1)
    (h01 : inner ℂ u0 u1 = 0) (h02 : inner ℂ u0 u2 = 0) (h12 : inner ℂ u1 u2 = 0) :
    inner ℂ u0 (gsResidual [u0, u1, u2] v) = 0 ∧ inner ℂ u1 (gsResidual [u0, u1, u2] v) = 0 ∧
      inner ℂ u2 (gsResidual [u0, u1, u2] v) = 0 := by
  have h10 : inner ℂ u1 u0 = 0 := inner_eq_zero_symm.1 h01
  have h20 : inner ℂ u2 u0 = 0 := inner_eq_zero_symm.1 h02
  have h21 : inner ℂ u2 u1 = 0 := inner_eq_zero_symm.1 h12
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [gsResidual, inner_sub_right, inner_add_right, inner_smul_right, h00, h11, h22,
    h01, h10, h02, h20, h12, h21]

theorem sum_inner_zero (us : List V) (c : V → ℂ) (r : V) (h : ∀ u ∈ us, inner ℂ u r = 0) :
    inner ℂ (us.map (fun u => c u • u)).sum r = 0 := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, inner_add_left, inner_smul_left]
    rw [h u (by simp), ih (fun w hw => h w (by simp [hw]))]
    simp

theorem inner_sum_self (us : List V) (v : V) :
    inner ℂ v (us.map (fun u => inner ℂ u v • u)).sum =
      (((us.map (fun u => ‖inner ℂ u v‖ ^ 2)).sum : ℝ) : ℂ) := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, inner_add_right, inner_smul_right, ih]
    rw [← inner_conj_symm v u, Complex.mul_conj']
    push_cast; ring

theorem res_self (us : List V) (v : V) (hv : ‖v‖ = 1)
    (horth : ∀ u ∈ us, inner ℂ u (gsResidual us v) = 0) :
    inner ℂ (gsResidual us v) (gsResidual us v) = (gsDenominatorSq us v : ℂ) := by
  have h0 := sum_inner_zero us (fun u => inner ℂ u v) _ horth
  conv_lhs => arg 2; rw [gsResidual]
  rw [inner_sub_left, h0, sub_zero, gsResidual, inner_sub_right, inner_sum_self,
    inner_self_eq_norm_sq_to_K, hv, gsDenominatorSq]
  push_cast; ring

theorem gsStep_props (us : List V) (v : V) (hv : ‖v‖ = 1) (hD : 0 < gsDenominatorSq us v)
    (horth : ∀ u ∈ us, inner ℂ u (gsResidual us v) = 0) :
    (∀ u ∈ us, inner ℂ u (gsStep us v) = 0) ∧ ‖gsStep us v‖ = 1 := by
  have hs := res_self us v hv horth
  rw [inner_self_eq_norm_sq_to_K] at hs
  have hn : ‖gsResidual us v‖ ^ 2 = gsDenominatorSq us v := by
    exact Complex.ofReal_injective (by simpa using hs)
  refine ⟨fun u hu => ?_, ?_⟩
  · simp [gsStep, inner_smul_right, horth u hu]
  · rw [gsStep, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 hD), ← Real.sqrt_sq (norm_nonneg (gsResidual us v)), hn]
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 hD).ne'

theorem norm_sq_eq (x : V) : ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]

theorem norm_phi (d : HardyParameters) (j : Fin 4) : ‖hardyPhi d j‖ = 1 := by
  have hx := d.normalized false
  have hy := d.normalized true
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [one_pow, norm_sq_eq]
  fin_cases j
  · simp [Fintype.sum_prod_type, phi0_apply]
    nlinarith
  · simp [Fintype.sum_prod_type, phi1_apply]
    linarith
  · simp [Fintype.sum_prod_type, phi2_apply]
    linarith
  · simp [Fintype.sum_prod_type, hardyPhi, tensorVec, ket]

theorem effectProb_pure (phi psi : V) :
    effectProb (pureDensity phi) (pureDensity psi) = ‖inner ℂ phi psi‖ ^ 2 := by
  have h : (pureDensity phi * pureDensity psi).trace = inner ℂ psi phi * inner ℂ phi psi := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply,
      inner_eq_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [effectProb, h, ← inner_conj_symm psi phi, Complex.conj_mul']
  norm_cast

theorem trace_pure (phi : V) : (pureDensity phi).trace = ((‖phi‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj']
  push_cast
  rfl

theorem effectProb_noisy (d : HardyParameters) (eta : ℝ) (phi : V) :
    effectProb (pureDensity phi) (noisyHardy d eta) =
      (1 - eta) / 4 * ‖phi‖ ^ 2 + eta * effectProb (pureDensity phi) (pureDensity (psiH d)) := by
  simp only [effectProb, noisyHardy, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, trace_pure, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul, Complex.ofReal_re]

end NoisyHardyAux

namespace NoisyHardyAux
open HardySuccessAux

theorem psiH_facts (d : HardyParameters) :
    ‖psiH d‖ = 1 ∧ inner ℂ (hardyPhi d 0) (psiH d) = 0 ∧
      inner ℂ (hardyPhi d 1) (psiH d) = 0 ∧ inner ℂ (hardyPhi d 2) (psiH d) = 0 := by
  have h0 := d.alpha_pos false
  have h1 := d.alpha_pos true
  have h0' := d.alpha_lt_one false
  have h1' := d.alpha_lt_one true
  have hx := d.normalized false
  have hy := d.normalized true
  have hD2 : 0 < gsDenominatorSq [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) := by
    rw [den2_eq]; nlinarith
  obtain ⟨o0, o1⟩ := res2_orth (hardyPhi d 0) (hardyPhi d 1) (hardyPhi d 2)
    (norm_phi d 0) (norm_phi d 1) (inner_phi01 d)
  set v2 := gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) with hv2
  obtain ⟨hv2o, hv2n⟩ := gsStep_props [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)
    (norm_phi d 2) hD2 (by simp [o0, o1])
  have hbe : 0 < ‖d.beta false * d.beta true‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    apply mul_pos <;> nlinarith
  have hpos : 0 < 1 - ‖d.alpha false * d.alpha true‖ ^ 2 := by
    rw [norm_mul, mul_pow]; nlinarith
  have hac : 0 < ‖d.alpha false * d.alpha true‖ ^ 2 := by
    rw [norm_mul, mul_pow]; positivity
  have hD3 : 0 < gsDenominatorSq [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) := by
    rw [hv2, den3_eq]; positivity
  obtain ⟨p0, p1, p2⟩ := res3_orth (hardyPhi d 0) (hardyPhi d 1) v2 (hardyPhi d 3)
    (norm_phi d 0) (norm_phi d 1) hv2n (inner_phi01 d) (hv2o _ (by simp)) (hv2o _ (by simp))
  obtain ⟨hpo, hpn⟩ := gsStep_props [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3)
    (norm_phi d 3) hD3 (by simp [p0, p1, p2])
  rw [psiH_eq, ← hv2]
  have q0 := hpo (hardyPhi d 0) (by simp)
  have q1 := hpo (hardyPhi d 1) (by simp)
  have q2 := hpo v2 (by simp)
  refine ⟨hpn, q0, q1, ?_⟩
  set psi := gsStep [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3)
  have hk : ((Real.sqrt (gsDenominatorSq [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)) : ℂ))⁻¹
      ≠ 0 := by
    simp [(Real.sqrt_pos.2 hD2).ne']
  have hr : inner ℂ (gsResidual [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)) psi = 0 := by
    rw [hv2, gsStep, inner_smul_left] at q2
    simpa [hk] using q2
  have he : hardyPhi d 2 = gsResidual [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) +
      (inner ℂ (hardyPhi d 0) (hardyPhi d 2) • hardyPhi d 0 +
        (inner ℂ (hardyPhi d 1) (hardyPhi d 2) • hardyPhi d 1 + 0)) := by
    simp [gsResidual]
  rw [he, inner_add_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    hr, q0, q1]
  simp

end NoisyHardyAux

open HardySuccessAux NoisyHardyAux in
theorem solution (d : HardyParameters) (eta : ℝ)
    (heta : 0 ≤ eta ∧ eta ≤ 1) :
    let p := hardyBehavior d (noisyHardy d eta)
    let q := hardyBehavior d (pureDensity (psiH d)) false false false false
    IsDensityMatrix (noisyHardy d eta) ∧
    p false false false false = eta * q + (1 - eta) / 4 ∧
    p true false false false = (1 - eta) / 4 ∧
    p false true false false = (1 - eta) / 4 ∧
    p true true true true = (1 - eta) / 4 ∧
    hardyStatistics p = ![eta * q + (1 - eta) / 4,
      -(1 - eta) / 4, -(1 - eta) / 4, -(1 - eta) / 4] := by
  intro p q
  obtain ⟨hn, o0, o1, o2⟩ := psiH_facts d
  have e3 : p false false false false = eta * q + (1 - eta) / 4 := by
    change effectProb (pureDensity (hardyPhi d 3)) (noisyHardy d eta) = _
    rw [effectProb_noisy, norm_phi]
    simp only [q]
    change _ = eta * effectProb (pureDensity (hardyPhi d 3)) (pureDensity (psiH d)) + _
    ring
  have e2 : p true false false false = (1 - eta) / 4 := by
    change effectProb (pureDensity (hardyPhi d 2)) (noisyHardy d eta) = _
    rw [effectProb_noisy, norm_phi, effectProb_pure, o2]; simp
  have e1 : p false true false false = (1 - eta) / 4 := by
    change effectProb (pureDensity (hardyPhi d 1)) (noisyHardy d eta) = _
    rw [effectProb_noisy, norm_phi, effectProb_pure, o1]; simp
  have e0 : p true true true true = (1 - eta) / 4 := by
    change effectProb (pureDensity (hardyPhi d 0)) (noisyHardy d eta) = _
    rw [effectProb_noisy, norm_phi, effectProb_pure, o0]; simp
  refine ⟨⟨?_, ?_⟩, e3, e2, e1, e0, ?_⟩
  · have hP : (pureDensity (psiH d)).PosSemidef := by
      have : pureDensity (psiH d) = Matrix.vecMulVec (psiH d) (star (psiH d)) := by
        ext i j; simp [pureDensity, Matrix.vecMulVec]
      rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _
    unfold noisyHardy
    refine Matrix.PosSemidef.add (Matrix.PosSemidef.one.smul ?_) (hP.smul ?_)
    · exact_mod_cast (by linarith : (0 : ℝ) ≤ (1 - eta) / 4)
    · exact_mod_cast heta.1
  · simp only [noisyHardy, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, trace_pure, hn]
    simp
  · ext i
    fin_cases i <;> simp [hardyStatistics, e3, e2, e1, e0] <;> ring
