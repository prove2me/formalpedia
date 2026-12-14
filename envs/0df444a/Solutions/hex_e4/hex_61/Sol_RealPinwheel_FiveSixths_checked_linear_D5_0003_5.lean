-- Prove2me | solution 5 for RealPinwheel.FiveSixths.checked_linear_D5_0003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.705706+00:00
-- url     : https://prove2.me/submissions/8bc8f387-53ce-42c9-974e-93481eaac300

import Definitions.hex_04.hex_ff.Def_RealPinwheel_FiveSixths_LinearTreeD5_0003
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : linearCoverCheck 216 codeFunctionD5 linearContextD5_0003 linearTreeD5_0003 = true := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
