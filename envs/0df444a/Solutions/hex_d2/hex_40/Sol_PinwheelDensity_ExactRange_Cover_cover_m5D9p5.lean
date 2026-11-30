-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D9p5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:13.877053+00:00
-- url     : https://prove2.me/submissions/57d82348-e1f6-4acd-85d7-b215419fc151

import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Theorems.hex_f5.hex_9f.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p5b

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨4, 25, true⟩, ⟨17, 100, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] :=
  cover_m5D9p5b
