-- Prove2me | Theorems.hex_18.hex_c7.Thm_Kyprianou_Ch08_StageB_killed_interval_density_linear_reward
-- name    : Kyprianou.Ch08.StageB.killed_interval_density_linear_reward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:57:19.58467+00:00
-- url     : https://prove2.me/theorems/18c769c3-e7f3-55e9-96bc-05de4f10e25b
-- title:
--   Integrating an arbitrary killed-interval reward gives two scale convolutions
-- statement:
--   Test the signed two-sided killed density against any reward integrable against both scale terms. The second convolution stops at the initial reserve because the scale vanishes on negative arguments. This applies to both exponential terminal-reward derivations and general pre-ruin occupation rewards.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Set Kyprianou.Ch08
open scoped Interval

theorem Kyprianou.Ch08.StageB.killed_interval_density_linear_reward (W f : ℝ → ℝ) (r b : ℝ) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hW : ∀ s < 0, W s = 0)
    (hiB : IntervalIntegrable (fun s => f s * W (b - s)) volume 0 b)
    (hiR : IntervalIntegrable (fun s => f s * W (r - s)) volume 0 b) :
    (∫ y in (0 : ℝ)..b, f y * killedIntervalDensity W b r y) =
      W r / W b * (∫ y in (0 : ℝ)..b, f y * W (b - y)) -
        ∫ y in (0 : ℝ)..r, f y * W (r - y) := by sorry
