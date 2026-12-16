-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_3_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:30:07.985313+00:00
-- url     : https://prove2.me/submissions/fd515a4e-3403-45fa-a0de-755b5e8ee22c

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_c3.hex_e5.Def_RNotes_PartII_Chapter04_Entry_4_3_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_3_4`

Title: Partial-theta Bailey identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.4, p. 90.
Follows from: `RNotes.PartII.Chapter04.Entry_4_3_4.identity`. rnote proves leftSeries a q = rightSeries a q on `sourceDomain`: ‖q‖<1 and ‖a q‖<1 (the node's hq and hregular), with left summand (q;q^2)_n (aq;q^2)_n a^n q^n/(-aq;q)_(2n+1) and right summand (-1)^n a^n q^(n(n+1)); summability of both is `Entry_4_3_4.leftTerm_summable` and `Entry_4_3_4.rightTerm_summable` (module Entry_4_3_4_Analytic). The node's Summable conjunct is leftTerm_summable; its HasSum
conjunct is rightTerm_summable.hasSum combined with `identity`.
Difference: rnote states tsum equality `leftSeries a q = rightSeries a q`; node states HasSum of the right series to the left tsum (immediate from rightTerm_summable).
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1)
    (hregular : ‖a * q‖ < 1) :
    Summable (fun n : ℕ =>
      qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n * a ^ n * q ^ n / qPoch (-a * q) q (2 * n + 1)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1)))
      ((∑' n : ℕ,
        qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n * a ^ n * q ^ n / qPoch (-a * q) q (2 * n + 1))) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hsource : RNotes.PartII.Chapter04.Entry_4_3_4.sourceDomain a q := ⟨hq, hregular⟩
  have hleft : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_3_4.leftTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_3_4.leftTerm_summable a q hsource
  have hright : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_3_4.rightTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_3_4.rightTerm_summable a q hsource
  have hid := RNotes.PartII.Chapter04.Entry_4_3_4.identity a q hsource
  refine ⟨?_, ?_⟩
  · simpa only [RNotes.PartII.Chapter04.Entry_4_3_4.leftTerm, qPoch,
      RNotes.Upstream.finiteQPoch, hqPoch_prod] using hleft
  · have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_3_4.rightTerm a q n)
        (RNotes.PartII.Chapter04.Entry_4_3_4.rightSeries a q) := hright.hasSum
    convert hhas using 1
    · ext n
      simp only [RNotes.PartII.Chapter04.Entry_4_3_4.rightTerm]
    · rw [← hid]
      simp only [RNotes.PartII.Chapter04.Entry_4_3_4.leftSeries,
        RNotes.PartII.Chapter04.Entry_4_3_4.leftTerm, qPoch,
        RNotes.Upstream.finiteQPoch, hqPoch_prod]
