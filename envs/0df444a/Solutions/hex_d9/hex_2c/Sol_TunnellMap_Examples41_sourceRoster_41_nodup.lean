-- Prove2me | solution 1 for TunnellMap.Examples41.sourceRoster_41_nodup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:21:45.747137+00:00
-- url     : https://prove2.me/submissions/bf3fab2b-b16c-4692-81cf-0dbaae2f0bc7

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_41.hex_fe.Thm_TunnellMap_Examples41_sourceRosterExec_41
import Theorems.hex_07.hex_1a.Thm_TunnellMap_sourceRosterExec_nodup


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : ([s1, s2, s3, s4] : List (BResidual 41)).Nodup := by
  have h := sourceRosterExec_nodup (n := 41)
  rwa [sourceRosterExec_41] at h
end TunnellMap.Examples41
