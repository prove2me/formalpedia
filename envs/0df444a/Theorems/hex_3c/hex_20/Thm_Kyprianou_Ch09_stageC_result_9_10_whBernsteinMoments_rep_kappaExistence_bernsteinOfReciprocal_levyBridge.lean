-- Prove2me | Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T17:16:05.722478+00:00
-- url     : https://prove2.me/theorems/3c2024c2-f240-5755-8f81-422d2e6fe79c
-- title:
--   Result 9.10, ladder repair K1 chain BRIDGE: LevyFoundations Levy processes are ProbabilityTheory Levy processes
-- statement:
--   Node BRIDGE of the ladder chain behind node K1 of the ladder repair of Theorem 9.10 of Kyprianou (2006), Chapter 9. The corpus carries two formalisations of a Levy process: `LevyFoundations.IsLevyProcess` (used by the Chapter 9 source model) and `ProbabilityTheory.IsLevyProcess` (used by the Chapter 3 strong Markov corpus, in particular by `strongMarkovAtExtendedStoppingTime`). This node is the bridge between them, for real-valued processes: every LevyFoundations Levy process is a ProbabilityTheory Levy process. The two structures have the same four fields in the same order, and the predicates they use agree definitionally: `HasStationaryIncrements` is defined as the pointwise `IdentDistrib` condition on increments that the LevyFoundations structure takes as its stationarity field; Mathlib's `HasIndepIncrements` is the `iIndepFun` condition on consecutive increments along monotone `Fin` chains that `HasIndependentIncrements` spells out through the (identical) increment function; and the two cadlag predicates unfold to the same right-continuity plus left-limit formula. The bridge is what allows the Chapter 3 strong Markov theorem to be applied to Chapter 9 source models in the first-passage step (node FP) of the K1 chain.
-- source:
--   Kyprianou (2006), Chapters 3, 7 and 9; node BRIDGE of the K1 ladder chain in the WORMHOLE/MDL v1.1 ladder repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-06.

import Mathlib
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
      LevyFoundations.IsLevyProcess X P → ProbabilityTheory.IsLevyProcess X P := by
  sorry

end Kyprianou.Ch09
