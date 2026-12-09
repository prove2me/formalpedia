-- Prove2me | Theorems.hex_3f.hex_77.Thm_Kyprianou_Ch10_Draft_main_10_repaired_v9
-- name    : Kyprianou.Ch10.Draft.main_10_repaired_v9
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T09:50:32.129255+00:00
-- url     : https://prove2.me/theorems/3f77cac6-e3e6-5977-9012-9d7614fcd4f6
-- title:
--   The sixteenth obligation set of the chapter main theorem, ninth revision: the faithful Theorem 10.1 and the guarded Exercise 10.3
-- statement:
--   The sixteen obligations of the chapter main theorem, ninth revision. Two obligations change against the seventh revision, which is the live parent card. Slot 1 now imports the faithful certificate certTheorem10_1 itself, proved by the Proved card Draft.result_10_1; the seventh revision imported the strictly weaker guarded sibling, because only the guarded sibling had a proof at that time. Slot 16 now imports the guarded Exercise 10.3 of the round thirty, whose four parts are four published Proved cards, because part (ii) of the printed exercise is not derivable from its own hypotheses and part (iii) clause (A) is false as printed. The other fourteen obligations are unchanged and are discharged by the same published cards. The published parent card certExercise10_3 remains Open and is not retired; the deviation is recorded in the round thirty mission comment.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty guarded Exercise 10.3 and the ninth revision of the chapter main theorem

import Definitions.hex_e6.hex_6d.Def_Kyprianou_Ch10_Round30

set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.main_10_repaired_v9 :
    Kyprianou.Ch10.Round30.chapterTenMainResultsRepairedV9 := by
  sorry
