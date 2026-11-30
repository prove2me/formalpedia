-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:35:10.097795+00:00
-- url     : https://prove2.me/submissions/d618b913-7776-416d-81dc-316636466a17

import Definitions.hex_79.hex_4a.Def_PinwheelDensity_ExactRange_Cert_m5D4
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D4 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D4 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨4, 13, 15, false⟩ (fullR 4 1 5) :=
  chunk_sound _ certM5D4 certOK_m5D4 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
