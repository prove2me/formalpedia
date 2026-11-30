-- Prove2me | Theorems.hex_1c.hex_d4.Thm_BS2_b3ba934b_RI_checked_type6_28_chunk128
-- name    : BS2_b3ba934b_RI_checked_type6_28_chunk128
-- status  : Proved
-- author  : @yousofy
-- created : 2026-10-27T19:46:00.400635+00:00
-- url     : https://prove2.me/theorems/1cd47031-ceb7-4145-bd04-e0e11ea985e1
-- title:
--   Sensitivity record certificate: checked_type6_28_chunk128
-- statement:
--   The original complete proof of ThreeBoundEndpoint40Records.checked_type6_28_chunk128, using only separately accepted record facts through data-only theorem interfaces. Natural-number index conversions are explicit reflexive equality transports; the proposition is unchanged.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordChecks059.lean; original SHA-256 8fc8923cb5f2a3e5c13928b8b8b424483b28231d12d750b62dd39835ae907b4d; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup

theorem BS2_b3ba934b_RI_checked_type6_28_chunk128 : ThreeBoundRecordLookup.checkCasesChunk ThreeBoundEndpoint40Records.tree [5,5,5,5,5,6] 128 64=true := by sorry
