-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_2_1_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:11:41.922679+00:00
-- url     : https://prove2.me/submissions/3e4bdb6e-308f-4ac7-945b-9a63310f93b3

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_0c.hex_f9.Def_RNotes_PartI_Chapter01_Entry_1_2_1
import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_2_1_p02`

Title: Denominator-cleared quintuple product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.2.1, p. 14, eq. (1.2.6).
Follows from: rnote theorem `RNotes.PartI.Chapter01.Entry_1_2_1.crossMultiplied` (statement def `RNotes.PartI.Chapter01.Entry_1_2_1.crossMultipliedStatement`: `lhs * denominator = numerator`); re-exported as `RNotes.PartI.Chapter01.Entry_1_2_1_Proof.entry`; statement: none in `RNotes/PartI/Chapter01/Statements.lean` (source locators only).
Difference: the imported module `RNotes.PartI.Chapter01.Entry_1_2_1` contains only the statement definitions; `crossMultiplied` lives in `RNotes.PartI.Chapter01.Entry_1_2_1_Quintuple` (same namespace), so the proof needs that import (or `Entry_1_2_1_Proof`).
Difference: same hypotheses (`‖l * x ^ 3‖ < 1` is rnote `sourceDomain`); no denominator condition on either side.
Difference: platform `ramanujanTheta` and `eulerF` (= `qPochInf q q`) versus rnote `RNotes.ramanujanTheta` (tsum of `ramanujanThetaTerm` with `thetaForwardExponent`/`thetaBackwardExponent`) and `RNotes.eulerFunction` (= `qPochhammerInfinity q q`); after unfolding they are the same bilateral series and the same product.
Difference: theta arguments are written like `(-(l ^ 2)) * (x ^ 3)` in the node and `-(lambda ^ 2 * x ^ 3)` in rnote (equal by `ring`/`neg_mul`).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry1_2_1_p02_theta (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := rfl

private theorem entry1_2_1_p02_euler (q : ℂ) :
    eulerF q = RNotes.eulerFunction q := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (l x : ℂ) (h : ‖l * x ^ 3‖ < 1) :
    (((ramanujanTheta (((-(l ^ 2)) * (x ^ 3))) (((-l) * (x ^ 6)))) + (x * (ramanujanTheta ((-l)) (((-(l ^ 2)) * (x ^ 9)))))) * (ramanujanTheta ((-x)) (((-l) * (x ^ 2))))) = ((ramanujanTheta ((-(x ^ 2))) (((-l) * x))) * (eulerF ((l * (x ^ 3))))) := by
  have hc := RNotes.PartI.Chapter01.Entry_1_2_1.crossMultiplied l x h
  simpa only [entry1_2_1_p02_theta, entry1_2_1_p02_euler,
    RNotes.PartI.Chapter01.Entry_1_2_1.crossMultipliedStatement,
    RNotes.PartI.Chapter01.Entry_1_2_1.lhs,
    RNotes.PartI.Chapter01.Entry_1_2_1.denominator,
    RNotes.PartI.Chapter01.Entry_1_2_1.numerator, neg_mul] using hc
