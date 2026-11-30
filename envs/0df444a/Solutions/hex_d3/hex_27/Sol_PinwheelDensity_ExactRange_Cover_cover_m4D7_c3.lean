-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D7_c3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:28:26.91526+00:00
-- url     : https://prove2.me/submissions/6d8d1b40-b36f-45e1-86bf-dec06307e237

import Definitions.hex_a2.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m4D7_c3
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D7_c3 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D7_c3 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 17, 20, false⟩
    [(⟨0, 1, true⟩, ⟨17, 95, false⟩), (⟨1, 8, true⟩, ⟨1, 4, false⟩), (⟨1, 8, false⟩, ⟨1, 4, false⟩), (⟨4, 33, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)] :=
  chunk_sound _ certM4D7_c3 certOK_m4D7_c3 [] (by simp)
    (bx 0)
    _ (by decide +kernel)
