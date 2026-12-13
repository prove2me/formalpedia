-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hazardSpatialParts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:08:21.443404+00:00
-- url     : https://prove2.me/submissions/fdda5e1e-dacc-444c-8320-6dc916834c77

import Mathlib
import Theorems.hex_53.hex_b1.Thm_RefractedLevy2010_Bridges_reflectedAbsolutelyContinuous

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution (V H : ℝ → ℝ) (b x : ℝ) (hbx : b≤x)
    (hAC : AbsolutelyContinuousOnInterval H b x)
    (hV : AbsolutelyContinuousOnInterval V 0 (x-b)) :
    (∫ z in b..x,V (x-z)*deriv H z) =
      V 0*H x-V (x-b)*H b+(∫ z in b..x,deriv V (x-z)*H z) := by
  let G (z : ℝ) := V (x-z)
  have hG : AbsolutelyContinuousOnInterval G b x :=
    RefractedLevy2010.Bridges.reflectedAbsolutelyContinuous V b x x hbx (by simpa only [sub_self] using hV)
  have e (z : ℝ) : deriv G z=-deriv V (x-z) := deriv_comp_const_sub V x z
  have h := hG.integral_mul_deriv_eq_deriv_mul hAC
  simpa only [e,G,sub_self,neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add] using h
