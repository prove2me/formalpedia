-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialOvershootMomentShiftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:25:23.792073+00:00
-- url     : https://prove2.me/submissions/e8a717fd-7b89-4089-a778-448baf7717be

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal)
    (alpha beta x : ℝ) :
    exponentialOvershootMoment P Y death alpha beta x =
      Real.exp (beta*x) * exponentialFirstPassageMoment P Y death alpha beta x := by
  unfold exponentialOvershootMoment exponentialFirstPassageMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : PassageFinite Y death x w
  · simp only [hw, if_true, passageOvershoot, ← Real.exp_add]
    congr 1 <;> ring
  · simp [hw]
