-- Prove2me | solution 1 for BS2_b3ba934b_RI_checked_type6_27_assembly_end
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T19:39:29.670909+00:00
-- url     : https://prove2.me/submissions/842b7152-111b-44ad-95b4-fe867f207fdf

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup

theorem solution : ThreeBoundRecordLookup.checkCasesFrom ThreeBoundEndpoint40Records.tree [5,5,5,5,5,5] 5184=true := ThreeBoundRecordLookup.checkCasesFrom_end ThreeBoundEndpoint40Records.tree [5,5,5,5,5,5] 5184 (by decide +kernel)
