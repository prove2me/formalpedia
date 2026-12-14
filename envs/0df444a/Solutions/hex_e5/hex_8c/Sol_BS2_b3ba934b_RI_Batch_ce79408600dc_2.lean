-- Prove2me | solution 2 for BS2_b3ba934b_RI_Batch_ce79408600dc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:29.248845+00:00
-- url     : https://prove2.me/submissions/7303f74d-2d1a-4e7b-a493-ebf98591d424

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [2,4,5,5,6]=true) ∧ (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [2,4,5,6,7]=true) ∧ (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [2,4,7,7,7]=true) ∧ True := by
  first | rfl | decide
