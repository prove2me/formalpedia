-- Prove2me | solution 2 for BS2_b3ba934b_RI_checked_type6_29_chunk1600
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:11.346501+00:00
-- url     : https://prove2.me/submissions/2bfa5b62-9c68-44d8-8c19-1020665b2dd9

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ThreeBoundRecordLookup.checkCasesChunk ThreeBoundEndpoint40Records.tree [5,5,5,5,5,7] 1600 64=true := by
  first | rfl | decide
