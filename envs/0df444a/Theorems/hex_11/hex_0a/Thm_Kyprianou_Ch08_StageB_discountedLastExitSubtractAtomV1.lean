-- Prove2me | Theorems.hex_11.hex_0a.Thm_Kyprianou_Ch08_StageB_discountedLastExitSubtractAtomV1
-- name    : Kyprianou.Ch08.StageB.discountedLastExitSubtractAtomV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:25:13.602264+00:00
-- url     : https://prove2.me/theorems/110a5ceb-8f7d-5799-8dda-054dc6cb7365
-- title:
--   Separate the time-zero atom from the discounted last exit
-- statement:
--   Separate the time-zero atom from the discounted last exit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_66.hex_e6.Thm_Kyprianou_Ch08_StageB_lastExitShifted_le_iff_futureNonnegativeV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.discountedLastExitSubtractAtomV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q y : ℝ) (hq : 0 < q) :
    (∫ w, discountedPositiveLastExit D.X q y w ∂P) =
      (∫ w, discountedAt q (lastExitShifted D.X y w) ∂P) -
        (P {w | NeverNegative D.X y w}).toReal := by sorry
