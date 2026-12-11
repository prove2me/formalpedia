-- Prove2me | Theorems.hex_0f.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_incidentForestMask_leafOrder
-- name    : AdaptiveRefresh.Main.RAMImplementation.incidentForestMask_leafOrder
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:44:42.565274+00:00
-- url     : https://prove2.me/theorems/0f27b19f-e2a2-561f-a54e-30d633dc5f2d
-- title:
--   Rank-tree order agrees with incident-edge order
-- statement:
--   Listing a vertex's active rank-tree leaves and decoding their indices gives the incident live edges in input order.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.incidentForestMask_leafOrder : ∀ (G : AdaptiveRefresh.Main.Graph) (d v : ℕ) (live : ℕ → Bool),
  List.length G ≤ 2 ^ d →
    have edge := fun j => List.getD G j { id := 0, u := 0, v := 0, weight := 0 };
    List.map (fun l => edge (l - 2 ^ d))
        (AdaptiveRefresh.Main.RAMImplementation.activeTreeLeaves
          (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask G d live v) d 1) =
      AdaptiveRefresh.Main.incident (List.map edge (List.filter live (List.range (List.length G)))) v := by sorry
