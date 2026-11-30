-- Prove2me | solution 1 for locallyPathConnectedSpace_of_locallyCompact_locallyConnected_metric__p2m_c2a26abc_6385_42b5_9f97_cf4fff41f315_a1
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-30T04:35:16.665728+00:00
-- url     : https://prove2.me/submissions/513321ee-fa3a-458f-8f18-35eb40d65f2b

import Mathlib
import Theorems.hex_5e.hex_3d.Thm_connectedOpen_isPathConnected__p2m_dcffbbe5_0237_46d9_b7d1_2133c55d3d1a_a1

set_option autoImplicit false

theorem solution
    {X : Type} [MetricSpace X] [LocallyCompactSpace X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  refine LocallyPathConnectedSpace.of_bases
    (fun x => LocallyConnectedSpace.open_connected_basis x) ?_
  intro x U hU
  exact connectedOpen_isPathConnected__p2m_dcffbbe5_0237_46d9_b7d1_2133c55d3d1a_a1
    hU.1 hU.2.2