-- Prove2me | Theorems.hex_12.hex_40.Thm_Kyprianou_Ch08_StageB_sourceFlatZeroScaleForcesCommonLowerBoundV1
-- name    : Kyprianou.Ch08.StageB.sourceFlatZeroScaleForcesCommonLowerBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:57:54.440457+00:00
-- url     : https://prove2.me/theorems/124086ce-e428-55cd-b72a-4a381aaafce7
-- title:
--   A flat zero-scale tail forces a common pathwise lower bound
-- statement:
--   If the zero scale function is constant above a positive lower buffer, the spectrally negative Lévy path almost surely stays above minus that buffer.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_c4.hex_8c.Thm_Kyprianou_Ch08_StageB_sourceSuppliedUpperIntervalScaleRatioV1
import Theorems.hex_0a.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result81_strict_exit_clocks_aemeasurable
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.sourceFlatZeroScaleForcesCommonLowerBoundV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (b : ℝ) (hb : 0 < b)
    (hflat : ∀ c : ℝ, b ≤ c → W 0 b = W 0 c) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, -b ≤ D.X t ω := by sorry
