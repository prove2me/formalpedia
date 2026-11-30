-- Prove2me | solution 1 for TunnellMap.Examples41.sourceRoster_41_orbit_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:21:39.766129+00:00
-- url     : https://prove2.me/submissions/ade1f114-aad8-4f18-91f9-e9797c05cc81

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_41.hex_fe.Thm_TunnellMap_Examples41_sourceRosterExec_41
import Theorems.hex_2c.hex_71.Thm_TunnellMap_sourceRosterExec_orbit_unique


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution (q : (bResidualInvolution 41).Orbit) :
    ∃! x : BResidual 41, x ∈ [s1, s2, s3, s4] ∧
      (bResidualInvolution 41).orbit x = q := by
  have h := sourceRosterExec_orbit_unique (n := 41) q
  rwa [sourceRosterExec_41] at h
end TunnellMap.Examples41
