-- Prove2me | Theorems.hex_06.hex_01.Thm_InventoryExperimentBias_proposition_3
-- name    : InventoryExperimentBias.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:13:10.376053+00:00
-- url     : https://prove2.me/theorems/06017a94-7414-572d-af74-ce685c4625ac
-- title:
--   Proposition 3 — asymptotically nonnegative GTE
-- statement:
--   Under Scenario 2, Assumption 1, and Assumptions 3--8, the limiting inferior of the finite-system GTE is nonnegative.
--
--   Differences from the source: none.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Proposition 3, p. 14

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

open Filter

namespace InventoryExperimentBias

universe u

/-- Proposition 3: Scenario 2 GTE has nonnegative limiting inferior. -/
theorem proposition_3 {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (hScenario : ScenarioTwo S) (hA1 : MeanFieldAssumptionOne S)
    (hA3 : AssumptionThree S) (hA4 : AssumptionFour S) (hA5 : AssumptionFive D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (hA8 : AssumptionEight A6 A7) :
    0 ≤ Filter.liminf (scenarioTwoGTE S) atTop := by sorry

end InventoryExperimentBias
