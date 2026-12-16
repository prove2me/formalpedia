-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_6_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:17.057458+00:00
-- url     : https://prove2.me/submissions/52adefa1-ffaf-4119-938f-6a0ca8674be0

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_2c.hex_1b.Def_RNotes_PartII_Chapter01_Entry_1_4_14
import Definitions.hex_ba.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_6_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_6_3`

Title: Alternating partial-theta transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.3, p. 25, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_6_3.regularLocusIdentity`. `Entry_1_6_3.regularLocusIdentity` under ‖q‖<1 and (-a*q;q)_(2n+1) ≠ 0 for all n (implied by the node's ha) states the node's identity.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: rnote writes the exponent n(n+1) as 2*triangular n (equal in ℕ).
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). `leftTerm_summable` is available.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ (2 * n) * q ^ (n * (n + 1)) /
      qPoch (-(a * q)) q (2 * n + 1)) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ (2 * n) * q ^ (n * (n + 1)) /
        qPoch (-(a * q)) q (2 * n + 1)) := by
  have harg : (-(a * q) : ℂ) = -a * q := by ring
  have htermL : (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_3.leftTerm a q n := by
    funext n
    simp only [RNotes.PartII.Chapter01.Entry_1_6_3.leftTerm,
      RNotesQseries.triangular]
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ (2 * n) *
      q ^ (n * (n + 1)) / qPoch (-(a * q)) q (2 * n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_3.literalRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_6_3.literalRightTerm
    rw [harg, RNotesQseries.two_mul_triangular]
  have hden : RNotes.PartII.Chapter01.Entry_1_6_3.DenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (k + 1) = -1 := by
      have hmul : a * q ^ (k + 1) = -((-a * q) * q ^ k) := by
        rw [pow_succ]
        ring
      rw [hmul, h]
    exact ha k h'
  have hsumL : Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2)) := by
    rw [htermL]
    exact RNotes.PartII.Chapter01.Entry_1_6_3.leftTerm_summable a q hq
  have hlit : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter01.Entry_1_6_3.literalRightTerm a q n) := by
    have hP : RNotes.qPochhammerInfinity (-a * q) q ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-a * q) q hq
        (RNotes.PartII.Chapter01.Entry_1_6_3.denominatorAdmissible_full a q hden)
    have hpt (n : ℕ) : RNotes.qPochhammerInfinity (-a * q) q *
        RNotes.PartII.Chapter01.Entry_1_6_3.literalRightTerm a q n =
        RNotes.PartII.Chapter01.Entry_1_6_3.continuedTerm a q n := by
      have hsplit := RNotes.qPochhammerInfinity_eq_finite_mul_shift
        (-a * q) q hq (2 * n + 1)
      have hdenn : RNotes.Upstream.finiteQPoch (-(a * q)) q (2 * n + 1) ≠ 0 := by
        simpa only [neg_mul] using hden n
      rw [hsplit]
      unfold RNotes.PartII.Chapter01.Entry_1_6_3.literalRightTerm
        RNotes.PartII.Chapter01.Entry_1_6_3.continuedTerm
      field_simp [hdenn]
    have hg : Summable (fun n : ℕ => RNotes.qPochhammerInfinity (-a * q) q *
        RNotes.PartII.Chapter01.Entry_1_6_3.literalRightTerm a q n) :=
      (RNotes.PartII.Chapter01.Entry_1_6_3.continuedTerm_summable a q hq).congr
        fun n => (hpt n).symm
    exact (summable_mul_left_iff hP).mp hg
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ (2 * n) *
      q ^ (n * (n + 1)) / qPoch (-(a * q)) q (2 * n + 1)) := by
    rw [htermR]
    exact hlit
  have hval : (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ (2 * n) *
        q ^ (n * (n + 1)) / qPoch (-(a * q)) q (2 * n + 1)) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_6_3.leftSeries a q =
      RNotes.PartII.Chapter01.Entry_1_6_3.literalRightSeries a q
    exact RNotes.PartII.Chapter01.Entry_1_6_3.regularLocusIdentity a q hq hden
  exact ⟨hsumL, hsumR, hval⟩
