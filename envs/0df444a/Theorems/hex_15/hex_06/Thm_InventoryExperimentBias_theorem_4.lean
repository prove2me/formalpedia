-- Prove2me | Theorems.hex_15.hex_06.Thm_InventoryExperimentBias_theorem_4
-- name    : InventoryExperimentBias.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:11:21.950131+00:00
-- url     : https://prove2.me/theorems/15063ad3-3e39-589a-bf35-8f412a3d0ca9
-- title:
--   Theorem 4 — asymptotically nonnegative SW bias
-- statement:
--   Under Scenario 2, Assumption 1, and Assumptions 3--8, switchback bias has nonnegative limiting inferior.
--
--   Differences from the source: none.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Theorem 4, p. 14

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

open Filter

namespace InventoryExperimentBias

universe u

/-- Theorem 4: SW bias has nonnegative limiting inferior. -/
theorem theorem_4 {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (hScenario : ScenarioTwo S) (hA1 : MeanFieldAssumptionOne S)
    (hA3 : AssumptionThree S) (hA4 : AssumptionFour S) (hA5 : AssumptionFive D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (hA8 : AssumptionEight A6 A7) :
    0 ≤ Filter.liminf (scenarioTwoSWBias S) atTop := by sorry

end InventoryExperimentBias
