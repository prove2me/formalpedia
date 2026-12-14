-- Prove2me | solution 2 for BS2_b3ba934b_RI_Batch_113c145a94cf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:26.712762+00:00
-- url     : https://prove2.me/submissions/33e82609-9b10-48e9-8df4-70ebac7d55f5

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [4,5,5,6,6]=true) ∧ True := by
  first | rfl | decide
