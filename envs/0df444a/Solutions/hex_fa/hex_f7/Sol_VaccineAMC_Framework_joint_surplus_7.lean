-- Prove2me | solution 1 for VaccineAMC.Framework.joint_surplus_7
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:03.262913+00:00
-- url     : https://prove2.me/submissions/45e50219-d66c-4125-90c2-5969712e1f9f

import Definitions.hex_60.hex_c6.Def_VaccineAMC_Framework_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
open VaccineAMC.Framework

set_option autoImplicit false

private theorem discounted_Ioi (r f a : ℝ) (hr : 0 < r) :
    discountedFlow r f (Ioi a) = f * (Real.exp (-(r * a)) / r) := by
  unfold discountedFlow
  rw [integral_const_mul]
  congr 1
  simpa only [neg_mul, neg_div_neg_eq] using
    integral_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) a

private theorem discounted_Ioo (r f T : ℝ) (hr : 0 < r) (hT : 0 ≤ T) :
    discountedFlow r f (Ioo 0 T) = f * ((1 - Real.exp (-(r * T))) / r) := by
  have hint : IntegrableOn (fun t : ℝ => f * Real.exp (-(r * t))) (Ioi 0) := by
    have he := integrableOn_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) (0 : ℝ)
    change Integrable (fun t : ℝ => f * Real.exp (-(r * t)))
      (volume.restrict (Ioi (0 : ℝ)))
    convert! he.const_mul f using 1 <;> simp only [neg_mul]
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hint hT
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at hsplit
  change discountedFlow r f (Ioi 0) - discountedFlow r f (Ioi T) =
    discountedFlow r f (Ioo 0 T) at hsplit
  rw [discounted_Ioi r f 0 hr, discounted_Ioi r f T hr] at hsplit
  simp only [mul_zero, neg_zero, Real.exp_zero] at hsplit
  rw [← hsplit]
  ring

theorem solution (θ : Params) (hS : θ.Standing) (hA1 : Assumption1 θ) (s F Q : ℝ)
    (hs : 0 < s) (hF : 0 < F) (hTemp : θ.r * F < s * Q) :
    jointTS θ s F Q Q = 1 / θ.r *
      (θ.α * θ.B Q - θ.c * Q +
        s * Q * (1 - Real.exp (-(θ.r * amcLength θ s F Q)))) := by
  have hr : 0 < θ.r := hS.1
  have hrf : 0 < θ.r * F := mul_pos hr hF
  have hden : 0 < s * Q - θ.r * F := sub_pos.mpr hTemp
  have hone : 1 < s * Q / (s * Q - θ.r * F) :=
    (one_lt_div hden).mpr (by linarith)
  have hT : 0 < amcLength θ s F Q := by
    unfold amcLength
    exact mul_pos (one_div_pos.mpr hr) (Real.log_pos hone)
  have hsets : Ioi (0 : ℝ) \ Ioo 0 (amcLength θ s F Q) = Ici (amcLength θ s F Q) := by
    ext x
    simp only [mem_diff, mem_Ioi, mem_Ioo, mem_Ici]
    constructor
    · rintro ⟨hx, hn⟩
      exact le_of_not_gt (fun ht => hn ⟨hx, ht⟩)
    · intro hx
      exact ⟨lt_of_lt_of_le hT hx, fun h => (not_lt_of_ge hx) h.2⟩
  unfold jointTS amcPeriod
  rw [if_pos hTemp, hsets]
  have htail : discountedFlow θ.r (flow θ Q) (Ici (amcLength θ s F Q)) =
      discountedFlow θ.r (flow θ Q) (Ioi (amcLength θ s F Q)) := by
    exact integral_Ici_eq_integral_Ioi
  rw [htail, discounted_Ioo _ _ _ hr hT.le, discounted_Ioi _ _ _ hr]
  unfold flow
  ring
