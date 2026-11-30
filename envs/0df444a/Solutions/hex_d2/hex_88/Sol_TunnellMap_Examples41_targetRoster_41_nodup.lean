-- Prove2me | solution 1 for TunnellMap.Examples41.targetRoster_41_nodup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:23:57.344367+00:00
-- url     : https://prove2.me/submissions/a0bd5ece-6637-4a00-b358-63a6aa58b025

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_77.hex_ac.Thm_TunnellMap_Examples41_targetRosterExec_41
import Theorems.hex_91.hex_66.Thm_TunnellMap_targetRosterExec_nodup


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : ([t1, t2, t3, t4] : List (AResidual 41)).Nodup := by
  have h := targetRosterExec_nodup (n := 41)
  rwa [targetRosterExec_41] at h
end TunnellMap.Examples41
