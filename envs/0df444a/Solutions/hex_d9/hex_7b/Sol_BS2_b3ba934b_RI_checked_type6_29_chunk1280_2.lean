-- Prove2me | solution 2 for BS2_b3ba934b_RI_checked_type6_29_chunk1280
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:28.127569+00:00
-- url     : https://prove2.me/submissions/2e087684-e229-4a1e-8b12-9c8a435dcbc9

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ThreeBoundRecordLookup.checkCasesChunk ThreeBoundEndpoint40Records.tree [5,5,5,5,5,7] 1280 64=true := by
  first | rfl | decide
