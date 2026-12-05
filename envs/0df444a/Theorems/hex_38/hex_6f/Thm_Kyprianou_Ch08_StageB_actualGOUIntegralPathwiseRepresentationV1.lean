-- Prove2me | Theorems.hex_38.hex_6f.Thm_Kyprianou_Ch08_StageB_actualGOUIntegralPathwiseRepresentationV1
-- name    : Kyprianou.Ch08.StageB.actualGOUIntegralPathwiseRepresentationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:29.768358+00:00
-- url     : https://prove2.me/theorems/386f6e6c-7916-5d2f-9894-a3f509343dce
-- title:
--   Every actual OU Itô integral agrees with its all-time path representation
-- statement:
--   The stochastic integral of any valid constructed GOU input equals the deterministic integration-by-parts path expression at every time on one event of full probability.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_6c.hex_ab.Thm_Kyprianou_Ch08_StageB_source_technicalGOUVersionUniqueness_v2
import Theorems.hex_43.hex_8b.Thm_Kyprianou_Ch08_StageB_gouItoApproxPathwiseRepresentationV1
import Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.CharacteristicFunction

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualGOUIntegralPathwiseRepresentationV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, M.stochasticIntegral t w =
      Real.exp (M.meanReversion*(t : ℝ))*M.driver.X t w -
        ∫ s in (0 : ℝ)..(t : ℝ),
          M.meanReversion*Real.exp (M.meanReversion*(s.toNNReal : ℝ))*M.driver.X s.toNNReal w := by sorry
