-- Prove2me | solution 2 for TaoFivePrimes.rh_fast_window256_compact_block61
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:35.101041+00:00
-- url     : https://prove2.me/submissions/80a63a58-a3c4-46cb-894c-326b87299262

import Definitions.hex_97.hex_63.Def_TaoFivePrimes_RHFastWindow256CompactReference
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : RHFastWindow256CompactReference.block 1952 2=true := by
  first | rfl | decide
