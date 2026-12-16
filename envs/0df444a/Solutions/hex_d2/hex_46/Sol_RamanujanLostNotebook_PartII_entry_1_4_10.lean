-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:56.50072+00:00
-- url     : https://prove2.me/submissions/bef85d78-aaac-4b42-a723-618c9127dc27

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_6d.hex_0e.Def_RNotes_PartII_Chapter01_Entry_1_4_10
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_10`

Title: Reciprocal Euler product and partial theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.10, p. 19, eq. (1.4.18).
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_10.identity`. `Entry_1_4_10.identity`: leftSeries q = rightSeries q/(q;q)_infty^2 on ‖q‖<1, with summability `leftSeries_summable`, `rightSeries_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Node writes 1/(q;q)_infty^2 * R; rnote R/(q;q)_infty^2.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ n / qPoch q q n ^ 2) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) ∧
    (∑' n : ℕ, q ^ n / qPoch q q n ^ 2) =
      1 / qPochInf q q ^ 2 * (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) := by
  have hleft : (fun n : ℕ => q ^ n / qPoch q q n ^ 2)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_10.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_4_10.leftTerm
    simp only [qPoch_eq_finiteQPoch]
  have hright : (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_10.rightTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_4_10.rightTerm
    simp only [RNotesQseries.triangular]
  have hs1 : Summable (fun n : ℕ => q ^ n / qPoch q q n ^ 2) := by
    rw [hleft]
    exact RNotes.PartII.Chapter01.Entry_1_4_10.leftSeries_summable q hq
  have hs2 : Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) := by
    rw [hright]
    exact RNotes.PartII.Chapter01.Entry_1_4_10.rightSeries_summable q hq
  have hval : (∑' n : ℕ, q ^ n / qPoch q q n ^ 2) =
      1 / qPochInf q q ^ 2 * (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) := by
    rw [hleft, hright]
    change RNotes.PartII.Chapter01.Entry_1_4_10.leftSeries q =
      1 / qPochInf q q ^ 2 * RNotes.PartII.Chapter01.Entry_1_4_10.rightSeries q
    rw [RNotes.PartII.Chapter01.Entry_1_4_10.identity q hq]
    have hinf : qPochInf q q = RNotes.qPochhammerInfinity q q := rfl
    rw [hinf]
    ring
  exact ⟨hs1, hs2, hval⟩
