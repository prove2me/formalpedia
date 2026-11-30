-- Prove2me | solution 1 for BookProof.ChapterStoneSeparable.mulSA_position_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-20T05:04:06.584439+00:00
-- url     : https://prove2.me/submissions/cc74ff73-7a31-4975-b9e7-63ccfb4a65e4

-- Generated from ChapterStoneSeparable.lean — solution of BookProof.ChapterStoneSeparable.mulSA_position_unbounded
import Mathlib
import Definitions.hex_9f.hex_0e.Def_ChapterStoneSeparable
import Theorems.hex_c2.hex_34.Thm_BookProof_ChapterUnboundedPosition_position_unbounded
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
import Definitions.hex_91.hex_58.Def_ChapterUnboundedPosition
open BookProof.ChapterStoneSeparable



open scoped InnerProductSpace
open Filter Topology


open BookProof.ChapterStoneResolvent BookProof.ChapterStoneMeasurable
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterUnboundedPosition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

set_option maxHeartbeats 1000000 in
theorem solution :
    ¬ ∃ C : ℝ, ∀ x : (mulSA positionField).domain,
      ‖(mulSA positionField).op x‖ ≤ C * ‖(x : L2Z)‖ := position_unbounded
