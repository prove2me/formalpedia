-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:44.20361+00:00
-- url     : https://prove2.me/submissions/4097e5de-39df-4344-9029-0b3f260ae04e

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_69.hex_09.Def_RNotes_PartII_Chapter04_Entry_4_2_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_2`

Title: Shifted Rogers parameter identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.2, p. 83.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_2.identity`. rnote proves (aq;q)_inf * sum a^n q^(n^2+n)/(q;q)_n = sum of the right-hand terms, for all complex a and ‖q‖<1, with summability of both sides (`Entry_4_2_2.leftTerm_summable`, `Entry_4_2_2.rightTerm_summable`). The right term is (-1)^n (aq;q)_n (1 - a q^(2n+1)) a^(2n) q^sourceExponent n / (q;q)_n with sourceExponent n = n(5n+3)/2, matching the node. Node follows from tsum equality plus the two
summabilities (HasSum from Summable.hasSum).
Difference: rnote states tsum equality `statement a q`; node asks for HasSum (follows from summability, which rnote proves separately).
Difference: Exponent n(5n+3)/2 appears as a division expression in node and as a polynomial normalized form in rnote (proved equal in rnote).
Difference: Notation: qPochhammerInfinity/Upstream.finiteQPoch versus qPochInf/qPoch (same products).
-/
namespace RamanujanLostNotebook.PartII

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      a ^ n * q ^ (n ^ 2 + n) / qPoch q q n) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) q n * (1 - a * q ^ (2 * n + 1)) * a ^ (2 * n) * q ^ (n * (5 * n + 3) / 2) / qPoch q q n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        a ^ n * q ^ (n ^ 2 + n) / qPoch q q n)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hleft : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_2.leftTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_2.leftTerm_summable a q hq
  have hright : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_2.rightTerm a q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_2.rightTerm_summable a q hq
  have hid := RNotes.PartII.Chapter04.Entry_4_2_2.identity a q hq
  refine ⟨?_, ?_⟩
  · simpa only [RNotes.PartII.Chapter04.Entry_4_2_2.leftTerm, qPoch,
      RNotes.Upstream.finiteQPoch, hqPoch_prod] using hleft
  · have hhas : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_2.rightTerm a q n)
        (RNotes.PartII.Chapter04.Entry_4_2_2.rightSeries a q) := hright.hasSum
    convert hhas using 1
    · ext n
      simp only [RNotes.PartII.Chapter04.Entry_4_2_2.rightTerm, qPoch,
        RNotes.Upstream.finiteQPoch, hqPoch_prod,
        RNotes.PartII.Chapter04.Entry_4_2_2.sourceExponent_eq_printed]
    · rw [← hid]
      simp only [RNotes.PartII.Chapter04.Entry_4_2_2.leftSeries,
        RNotes.PartII.Chapter04.Entry_4_2_2.leftTerm, qPoch, qPochInf,
        RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
        RNotes.Upstream.finiteQPoch, hqPoch_prod]
