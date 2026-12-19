-- Prove2me | Theorems.hex_29.hex_dd.Thm_InventoryExperimentBias_lemma_1
-- name    : InventoryExperimentBias.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:49.468049+00:00
-- url     : https://prove2.me/theorems/29dd5bff-4665-5904-8b3e-0af1d3965c30
-- title:
--   Lemma 1 — common structural interval
-- statement:
--   There are negative period thresholds with a negative common maximum such that every error parameter in the common open-left interval yields either the weakly slack case or the strictly interior case, including strict separation from every true lower support.
--
--   Differences from the source: none.
-- source:
--   Xinqi Chen, Xingyu Bai, Zeyu Zheng and Nian Si, arXiv:2501.11996v4, Lemma 1, p. 10

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

namespace InventoryExperimentBias

universe u

/-- Lemma 1: period thresholds have a negative common maximum and exclude partial binding
throughout the whole open-left interval. -/
theorem lemma_1 {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S) :
    ∃ threshold : Fin T → ℝ, ∃ common : ℝ,
      (∀ t, threshold t < 0) ∧ IsCommonLower threshold common ∧ common < 0 ∧
      ∀ t Delta, common < Delta → Delta ≤ 0 → StructuralCase S Delta t := by sorry

end InventoryExperimentBias
