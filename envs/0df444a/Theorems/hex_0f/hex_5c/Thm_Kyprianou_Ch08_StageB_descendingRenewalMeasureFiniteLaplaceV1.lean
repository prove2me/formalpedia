-- Prove2me | Theorems.hex_0f.hex_5c.Thm_Kyprianou_Ch08_StageB_descendingRenewalMeasureFiniteLaplaceV1
-- name    : Kyprianou.Ch08.StageB.descendingRenewalMeasureFiniteLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:38:13.752627+00:00
-- url     : https://prove2.me/theorems/0f5c022a-b190-59f0-b3d1-3f705d0eedea
-- title:
--   The subcritical descending renewal kernel and its Laplace transform
-- statement:
--   The descending renewal kernel is the positive half-line jump-tail density divided by the positive bounded-variation drift. If the tail is integrable and its mass after scaling is less than one, the kernel has total mass less than one, is supported on nonnegative values, is absolutely continuous, and its Laplace transform is the scaled weighted tail integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open MeasureTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.descendingRenewalMeasureFiniteLaplaceV1 (jump : Measure ℝ) (d : ℝ) (hd : 0 < d)
    (hK : IntegrableOn (descendingJumpTail jump) (Ioi 0) volume)
    (hgap : d⁻¹ * (∫ y in Ioi (0 : ℝ), descendingJumpTail jump y) < 1) :
    let ν := descendingRenewalMeasure jump d
    ν (Iio 0) = 0 ∧ ν ≪ (volume : Measure ℝ) ∧ ν univ < 1 ∧
    ∀ b : ℝ, 0 < b →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-b * y)) ∂ν) =
        ENNReal.ofReal (d⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-b * y) * descendingJumpTail jump y) := by sorry
