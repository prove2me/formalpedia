-- Prove2me | Theorems.hex_04.hex_98.Thm_VHC_YoungControl_gateInstance_correct
-- name    : VHC.YoungControl.gateInstance_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:10:53.147503+00:00
-- url     : https://prove2.me/theorems/04981225-798f-5cef-9aec-a28a9b2b7ea1
-- title:
--   Two-vertex reduction preserves controlled graph membership
-- statement:
--   For every graph instance x, adding at most k vertices can place the old target in a minimum vertex cover if and only if adding at most k vertices in the transformed graph can place the new target in a maximum independent set.
-- source:
--   Supporting construction for Theorem 10 of Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, https://arxiv.org/abs/1811.05438. The two-vertex construction works directly with addition.

import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
open VHC VHC.YoungControl Finset

theorem VHC.YoungControl.gateInstance_correct (x : MemberAddInput) :
    VCMemberAdd x ↔ ISMemberAdd (gateInstance x) := by sorry
