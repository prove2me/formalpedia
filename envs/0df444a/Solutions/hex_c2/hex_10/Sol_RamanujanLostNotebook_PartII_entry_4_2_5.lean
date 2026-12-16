-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:28:58.847859+00:00
-- url     : https://prove2.me/submissions/7caa0978-5494-4dc8-bc60-b97fd4edba3c

import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_76.hex_82.Def_RNotes_PartII_Chapter04_Entry_4_2_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_2_5`

Title: Corrected lambda transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.5, p. 84.
Follows from: `RNotes.PartII.Chapter04.Entry_4_2_5.identity`. rnote proves the corrected statement prefactor(l,q) * leftSeries = rightSeries, where prefactor is (l q;q)_inf and rightSeries is the sum over n>=0 of homogeneousPoch a l q n * regularizedAlphaCore l q n * l^n q^(2n^2) / ((q;q)_n (aq;q)_n), under ‖q‖<1 and (aq;q)_n nonzero for all n (the same hypothesis as the node's hregular). The n=0 term is 1 (`rightTerm_zero`), so rightSeries = 1 + tail, i.e. the
node's HasSum over n+1 is (l q;q)_inf * left - 1. rnote also proves the printed statement (with the extra +1 and sum starting at 0) is false (`printedStatement_false`), consistent with the node being the corrected form. Summability: `Entry_4_2_5.leftTerm_summable`, `Entry_4_2_5.rightTerm_summable`.
Difference: node states the tail (index n+1) with the constant moved to the right as -1; rnote states the full tsum starting at n=0 whose zeroth term is 1 (needs a one-term split).
Difference: node's numerator ch04ScaledPoch a l q (n+1) = prod_{k<n+1}(a - l q^k) equals rnote's homogeneousPoch a l q (n+1); node's (lq;q)_n * (1 - l q^(2(n+1))) equals rnote's regularizedAlphaCore l q (n+1).
Difference: node says hregular as forall k, 1 - a q^(k+1) <> 0; rnote's DenominatorAdmissible a q is forall n, (aq;q)_n <> 0 (equivalent).
Difference: rnote's literalCorrectedIdentity is the variant with (l/a;q)_(n+1) a^(n+1) and a <> 0; the node uses the homogeneous version, which is `identity`.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a l q : ℂ) (hq : ‖q‖ < 1)
    (hregular : ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0) :
    Summable (fun n : ℕ =>
      l ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) ∧
    HasSum (fun n : ℕ =>
      ch04ScaledPoch a l q (n + 1) * qPoch (l * q) q ((n + 1) - 1) * (1 - l * q ^ (2 * (n + 1))) * l ^ (n + 1) * q ^ (2 * (n + 1) ^ 2) / (qPoch q q (n + 1) * qPoch (a * q) q (n + 1)))
      ((qPochInf (l * q) q) * (∑' n : ℕ,
        l ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) + (-1)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hqPoch_eq : ∀ (x y : ℂ) (m : ℕ),
      qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
    intro x y m
    change qPoch x y m = RNotesQseries.qPoch x y m
    rw [hqPoch_prod]
    rfl
  have hden : RNotes.PartII.Chapter04.Entry_4_2_5.DenominatorAdmissible a q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [RNotes.Upstream.finiteQPoch_succ]
        apply mul_ne_zero ih
        have hfac : (a * q) * q ^ n = a * q ^ (n + 1) := by ring
        rw [hfac]
        exact hregular n
  have hleft : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_5.leftTerm a l q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_5.leftTerm_summable a l q hq hden
  have hright : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_5.rightTerm a l q n) :=
    RNotes.PartII.Chapter04.Entry_4_2_5.rightTerm_summable a l q hq hden
  have hid := RNotes.PartII.Chapter04.Entry_4_2_5.identity a l q hq hden
  simp only [RNotes.PartII.Chapter04.Entry_4_2_5.correctedStatement] at hid
  have hrightTail : Summable (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_5.rightTerm a l q (n + 1)) :=
    (summable_nat_add_iff 1).2 hright
  have htail : HasSum (fun n : ℕ => RNotes.PartII.Chapter04.Entry_4_2_5.rightTerm a l q (n + 1))
      (RNotes.PartII.Chapter04.Entry_4_2_5.prefactor l q *
        RNotes.PartII.Chapter04.Entry_4_2_5.leftSeries a l q - 1) := by
    have hsplit := hright.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hsplit
    have h0 : RNotes.PartII.Chapter04.Entry_4_2_5.rightTerm a l q 0 = 1 :=
      RNotes.PartII.Chapter04.Entry_4_2_5.rightTerm_zero a l q
    rw [h0] at hsplit
    have htail_eq : (∑' n : ℕ, RNotes.PartII.Chapter04.Entry_4_2_5.rightTerm a l q (n + 1)) =
        RNotes.PartII.Chapter04.Entry_4_2_5.rightSeries a l q - 1 := by
      simp only [RNotes.PartII.Chapter04.Entry_4_2_5.rightSeries]
      rw [← hsplit]
      ring
    convert hrightTail.hasSum using 1
    rw [htail_eq, ← hid]
  refine ⟨?_, ?_⟩
  · convert hleft using 1
    funext n
    simp only [hqPoch_eq]
    simp only [RNotes.PartII.Chapter04.Entry_4_2_5.leftTerm,
      RNotes.PartII.Chapter04.Entry_4_2_5.leftExponent]
  · convert htail using 1
    · funext n
      rw [show (n + 1) - 1 = n by omega]
      simp only [hqPoch_eq]
      simp only [RNotes.PartII.Chapter04.Entry_4_2_5.rightTerm,
        RNotes.PartII.Chapter04.Entry_4_2_5.homogeneousPoch,
        RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch,
        RNotes.PartII.Chapter04.Entry_4_2_1.regularizedAlphaCore,
        RNotes.PartII.Chapter04.Entry_4_2_5.rightExponent,
        ch04ScaledPoch]
      ring_nf
    · simp only [hqPoch_eq]
      simp only [RNotes.PartII.Chapter04.Entry_4_2_5.prefactor,
        RNotes.PartII.Chapter04.Entry_4_2_5.leftSeries,
        RNotes.PartII.Chapter04.Entry_4_2_5.leftTerm,
        RNotes.PartII.Chapter04.Entry_4_2_5.leftExponent,
        qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
      ring
