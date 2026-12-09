-- Prove2me | Theorems.hex_03.hex_4d.Thm_Kyprianou_Ch10_Round30_exercise_10_3_guarded
-- name    : Kyprianou.Ch10.Round30.exercise_10_3_guarded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T09:46:27.451399+00:00
-- url     : https://prove2.me/theorems/034ded43-8e13-5c2f-bee2-0dbfba0a295a
-- title:
--   The guarded Exercise 10.3, with the part ii and part iii deviations recorded
-- statement:
--   The guarded Exercise 10.3 of Kyprianou (2006), Chapter 10. The hypotheses are those of the published parent certificate; the conclusion is the conjunction of the four parts, with part (ii) taken under two guards and part (iii) under the logarithmic-moment guard. Part (ii) as printed is not derivable from its own hypotheses: the escape route needs the population path to be right-continuous almost surely under the tilted law, and the cadlag hypothesis gives right-continuity only under the original law, because the conditioned law is not known to be absolutely continuous with respect to it; the guard adds that clause and the growth of the mechanism, which is the reading of the Proved donor Exercise103Repair.exercise_10_3_critical_regular. Part (iii) clause (A), the Bochner identity between the scaled jump kernel and the closed form of the mechanism, is false as printed: without the logarithmic-moment hypothesis the Bochner integral of the non-integrable integrand is the junk value zero while the closed form carries sigma squared theta over two, so the identity would demand zero equals a positive number; the guard asserts clause (A) only under FiniteXLogX, which is the Proved donor Draft.exercise_10_3_iii_repaired. Clause (B) of part (iii) is unchanged. The published parent card certExercise10_3 is neither discharged nor retired: the deviation from the printed statement is recorded here and in the round thirty mission comment.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty guarded Exercise 10.3 and the ninth revision of the chapter main theorem

import Definitions.hex_e6.hex_6d.Def_Kyprianou_Ch10_Round30

set_option autoImplicit false

theorem Kyprianou.Ch10.Round30.exercise_10_3_guarded :
    Kyprianou.Ch10.Round30.certExercise10_3_v2 := by
  sorry
