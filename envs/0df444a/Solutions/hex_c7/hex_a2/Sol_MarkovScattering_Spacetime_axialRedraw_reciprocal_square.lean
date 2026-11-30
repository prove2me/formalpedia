-- Prove2me | solution 1 for MarkovScattering.Spacetime.axialRedraw_reciprocal_square
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:39:21.883746+00:00
-- url     : https://prove2.me/submissions/21976305-ef4e-4e3e-a127-346375b9dcca

import Theorems.hex_67.hex_b2.Thm_MarkovScattering_Spacetime_axialDoppler_pos
import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem solution {E q : ℝ} (hE : |q| < E) :
    axialRedraw (fun c => 1 / (E - q * c) ^ 2) = 1 / (E ^ 2 - q ^ 2) := by
  have hEpos := (abs_nonneg q).trans_lt hE
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hD {c : ℝ} (hc : c ∈ uIcc (-1 : ℝ) 1) : 0 < E - q * c :=
    axialDoppler_pos hE (by simpa only [uIcc_of_le hle] using hc)
  have hcontinuous : ContinuousOn (fun c : ℝ => 1 / (E - q * c) ^ 2) (uIcc (-1 : ℝ) 1) :=
    continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      (fun _ hc => pow_ne_zero _ (hD hc).ne')
  have hderiv (c : ℝ) (hc : c ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t / (E * (E - q * t))) (1 / (E - q * c) ^ 2) c := by
    have hden := (((hasDerivAt_id c).const_mul q).const_sub E).const_mul E
    have h := (hasDerivAt_id c).div hden (mul_ne_zero hEpos.ne' (hD hc).ne')
    convert h using 1 <;> first
    | rfl
    | (try simp only [id_eq, mul_one]); field_simp [hEpos.ne', (hD hc).ne']; ring
  have hpos : 0 < E - q := by linarith only [hE, le_abs_self q]
  have hneg : 0 < E + q := by linarith only [hE, neg_le_abs q]
  unfold axialRedraw
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontinuous.intervalIntegrable]
  have hdiff : E ^ 2 - q ^ 2 = (E - q) * (E + q) := by ring
  rw [hdiff]
  field_simp [hEpos.ne', hpos.ne', hneg.ne']
  ring
