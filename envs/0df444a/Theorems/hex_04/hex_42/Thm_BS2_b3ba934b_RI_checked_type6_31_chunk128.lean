-- Prove2me | Theorems.hex_04.hex_42.Thm_BS2_b3ba934b_RI_checked_type6_31_chunk128
-- name    : BS2_b3ba934b_RI_checked_type6_31_chunk128
-- status  : Proved
-- author  : @yousofy
-- created : 2026-10-27T19:35:00.760163+00:00
-- url     : https://prove2.me/theorems/044255e6-a796-4289-a471-123bf5fef3b7
-- title:
--   Sensitivity record certificate: checked_type6_31_chunk128
-- statement:
--   The original complete proof of ThreeBoundEndpoint40Records.checked_type6_31_chunk128, using only separately accepted record facts through data-only theorem interfaces. Natural-number index conversions are explicit reflexive equality transports; the proposition is unchanged.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordChecks063.lean; original SHA-256 be473fbf748907b12f5977b479be61994a26245bca16188173dfe2b2df4c0721; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup

theorem BS2_b3ba934b_RI_checked_type6_31_chunk128 : ThreeBoundRecordLookup.checkCasesChunk ThreeBoundEndpoint40Records.tree [5,5,5,5,7,7] 128 64=true := by sorry
