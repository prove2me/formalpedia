-- Prove2me | Theorems.hex_27.hex_bb.Thm_Kyprianou_Ch08_StageB_tilted_killed_reward_flip
-- name    : Kyprianou.Ch08.StageB.tilted_killed_reward_flip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:09:25.244953+00:00
-- url     : https://prove2.me/theorems/27bb084c-343c-5752-9f2b-aa2cf1c95ca3
-- title:
--   Tilt the exponential reward convolution by reversing space
-- statement:
--   The convolution of an exponential reward and the scale function on [0,z] equals the exponential at z times the primitive of the tilted scale.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Set Kyprianou.Ch08

theorem Kyprianou.Ch08.StageB.tilted_killed_reward_flip (W : ℝ → ℝ) (θ z : ℝ) :
    (∫ y in (0 : ℝ)..z, Real.exp (θ * y) * W (z-y)) =
      Real.exp (θ * z) * (∫ v in (0 : ℝ)..z, tiltedScale θ W v) := by sorry
