-- Prove2me | Theorems.hex_3a.hex_58.Thm_Kyprianou_Ch08_StageB_finiteMeasureCdfPointwiseFromLaplaceV1
-- name    : Kyprianou.Ch08.StageB.finiteMeasureCdfPointwiseFromLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:18:30.786286+00:00
-- url     : https://prove2.me/theorems/3a58d034-0ac4-4c95-a2c0-249ea81882b9
-- title:
--   Pointwise identification of a finite renewal cumulative from its transform
-- statement:
--   For a finite measure on the nonnegative half-line with absolutely continuous positive restriction, any continuous nonnegative function with the same cumulative Laplace transform equals its cumulative mass at every nonnegative argument, including the atom at zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Theorems.hex_2e.hex_77.Thm_AvramDividend_Classical_continuous_measureReal_Iic_of_finite_noAtoms
import Theorems.hex_b6.hex_ce.Thm_AvramDividend_Classical_rightContinuous_cumulative_toReal_of_finite
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.finiteMeasureCdfPointwiseFromLaplaceV1 (m : Measure ℝ) [IsFiniteMeasure m]
    (hs : m (Iio 0) = 0) (ha : m.restrict (Ioi 0) ≪ (volume : Measure ℝ))
    (W : ℝ → ℝ) (hWc : ContinuousOn W (Ici 0)) (hW0 : ∀ x, 0 < x → 0 ≤ W x)
    (hLap : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun x => Real.exp (-s*x) * W x) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * W x) =
        (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * (m (Iic x)).toReal) ∧
      IntegrableOn (fun x => Real.exp (-s*x) * (m (Iic x)).toReal) (Ioi 0) volume) :
    ∀ x : ℝ, 0 ≤ x → W x = (m (Iic x)).toReal := by sorry
