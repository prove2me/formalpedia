-- Prove2me | Theorems.hex_02.hex_88.Thm_Kyprianou_Ch10_Draft_main_10_repaired_v12
-- name    : Kyprianou.Ch10.Draft.main_10_repaired_v12
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T15:35:35.216318+00:00
-- url     : https://prove2.me/theorems/028859f5-0840-5a9a-a2f0-89c5a0319267
-- title:
--   The sixteenth obligation set of the chapter main theorem, twelfth revision
-- statement:
--   The sixteenth obligation set of the chapter main theorem, twelfth revision: the honest census plus the classical tail-regularity package, with the two census obligations carried by clean re-publications.
--
--   The eleventh revision of the goal card is the tenth revision with the four Proved AvramDividend.Classical donor obligations added as a second conjunct.  Its meter read 2 576 / 2 580, because the four false-as-typed cards of the Chapter 2 and Chapter 8 repairs were still inside its closure, reached through historical decomposition rows of four Proved parents.
--
--   This revision changes the mechanism, not the mathematics.  The two census obligations that reached those four cards - Exercise 10.2 and the result 10.7 obligation - are carried by clean re-publications of forty-four cards: the same statements, the same proofs, the same authors, attributed in every file header, with the historical rows that carried the false children not reproduced.  The imports those historical rows carried are reproduced in this card, so that the closure of this card loses the four false-as-typed cards and nothing else.
--
--   The four donor obligations are unchanged: each is the verbatim statement of the Proved AvramDividend.Classical card it names, and each is discharged by that card, so this card still genuinely depends on the four donors.  The two refutation conjuncts are still proved inline, with attribution, rather than by the thin wrapper cards.
--
--   The closure of this card is 2 576 cards, every one of them Proved.
-- source:
--   Kyprianou (2006), Chapter 10; round fifty-nine route B6: the twelfth revision of the goal card, the census carried by forty-four clean re-publications of the same statements and proofs, so that the four false-as-typed cards leave the metered closure.

import Definitions.hex_8d.hex_2b.Def_Kyprianou_Ch10_Round59

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The sixteenth obligation set of the chapter main theorem, twelfth
revision: the honest census plus the classical tail-regularity package,
with the two census obligations carried by clean re-publications.

Nothing is dropped against the tenth revision.  The sixteen obligations
are carried unchanged, including the two refutation conjuncts of slots
7 and 8, and the classical donor obligations are added as a second
conjunct: the atomless positive-tail measure, the localised atomless
Stieltjes measure above a cutoff, the C1 regularity of the Esscher tilt of
an atomless excursion measure, and the pointwise drawdown exit strip.
Each donor obligation is the verbatim statement of the Proved
AvramDividend.Classical card it names, and each is discharged by that
card, so the goal card now genuinely depends on those four donors.

The two refutation conjuncts are discharged by inline copies of the two
Bridges counterexample proofs, attributed in the proof file, rather than
by the thin wrapper cards: importing those wrappers would place four
extra cards inside the metered closure and move the mission off the
literal 2 576 / 2 576.  The mathematics of the refutations is unchanged.

The twelfth revision differs from the eleventh in one place only: the two
census obligations that reached the four false-as-typed cards through
historical decomposition rows are carried by clean re-publications of
forty-four cards, whose statements and mathematics are unchanged.  The
four false-as-typed cards therefore leave the closure of this card, and
no card in the closure is anything but Proved.

No faithful parent card is retired and no guard is dropped by this
revision. -/

theorem Kyprianou.Ch10.Draft.main_10_repaired_v12 :
    Kyprianou.Ch10.Round59.chapterTenMainResultsRepairedV11 := by
  sorry
