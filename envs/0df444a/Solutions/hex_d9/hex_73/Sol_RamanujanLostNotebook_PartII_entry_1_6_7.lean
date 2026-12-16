-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_6_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:39.620623+00:00
-- url     : https://prove2.me/submissions/605a51f7-6983-43d7-8679-3676cc63c3ee

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_08.hex_44.Def_RNotes_PartII_Chapter01_Entry_1_6_7
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_6_7`

Title: Euler product and quadratic bivariate series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.7, p. 27, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_6_7.regularLocusIdentity`. `Entry_1_6_7.regularLocusIdentity` under ‖q‖<1, ‖a‖<1 and (b*q;q)_n ≠ 0 for all n states (a;q)_infty * sum a^n/((q)_n (bq)_n) = sum a^n b^n q^(n^2)/((q)_n (bq)_n), the node.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ 1) :
    Summable (fun n : ℕ => a ^ n / (qPoch q q n * qPoch (b * q) q n)) ∧
    Summable (fun n : ℕ => a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (b * q) q n)) ∧
    qPochInf a q * (∑' n : ℕ, a ^ n / (qPoch q q n * qPoch (b * q) q n)) =
      (∑' n : ℕ, a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (b * q) q n)) := by
  have htermL : (fun n : ℕ => a ^ n / (qPoch q q n * qPoch (b * q) q n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_7.literalLeftTerm a b q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_6_7.literalLeftTerm
    simp only [qPoch_eq_finiteQPoch]
  have htermR : (fun n : ℕ => a ^ n * b ^ n * q ^ (n ^ 2) /
      (qPoch q q n * qPoch (b * q) q n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_6_7.literalRightTerm a b q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_6_7.literalRightTerm
    simp only [qPoch_eq_finiteQPoch]
  have hden : RNotes.PartII.Chapter01.Entry_1_6_7.DenominatorAdmissible b q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : b * q ^ (k + 1) = 1 := by
      calc
        b * q ^ (k + 1) = (b * q) * q ^ k := by
          rw [pow_succ]
          ring
        _ = 1 := h.symm
    exact hb k h'
  have hsource : RNotes.PartII.Chapter01.Entry_1_6_7.sourceDomain a q := ⟨hq, ha⟩
  have hP : RNotes.qPochhammerInfinity (b * q) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hden
  have hdouble := RNotes.PartII.Chapter01.Entry_1_6_7.doubleTerm_summable a b q hsource
  have hiter := hdouble.hasSum.prod_fiberwise fun n => (hdouble.prod_factor n).hasSum
  have hcontL : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter01.Entry_1_6_7.continuedLeftTerm a b q n) :=
    hiter.summable.congr fun n =>
      RNotes.PartII.Chapter01.Entry_1_6_7.row_eq_continuedLeftTerm a b q n hsource
  have hptL (n : ℕ) :
      RNotes.qPochhammerInfinity (b * q) q *
          RNotes.PartII.Chapter01.Entry_1_6_7.literalLeftTerm a b q n =
        RNotes.PartII.Chapter01.Entry_1_6_7.continuedLeftTerm a b q n := by
    have hsplit := RNotes.qPochhammerInfinity_eq_finite_mul_shift (b * q) q hq n
    have hqden := RNotes.finiteEulerPochhammer_ne_zero q hq n
    have hbden := hden n
    rw [hsplit]
    unfold RNotes.PartII.Chapter01.Entry_1_6_7.literalLeftTerm
      RNotes.PartII.Chapter01.Entry_1_6_7.continuedLeftTerm
    field_simp [hqden, hbden]
  have hsumL : Summable (fun n : ℕ => a ^ n / (qPoch q q n * qPoch (b * q) q n)) := by
    rw [htermL]
    have hg : Summable (fun n : ℕ =>
        RNotes.qPochhammerInfinity (b * q) q *
          RNotes.PartII.Chapter01.Entry_1_6_7.literalLeftTerm a b q n) :=
      hcontL.congr fun n => (hptL n).symm
    exact (summable_mul_left_iff hP).mp hg
  have hdouble161 := RNotes.PartII.Chapter01.Entry_1_6_1.doubleTerm_summable b (a * b) q hq
  have hiter161 := hdouble161.hasSum.prod_fiberwise fun n =>
    (hdouble161.prod_factor n).hasSum
  have hext : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter01.Entry_1_6_1.extendedLeftTerm b (a * b) q n) :=
    hiter161.summable.congr fun n =>
      (RNotes.PartII.Chapter01.Entry_1_6_1.extendedLeftTerm_eq_row b (a * b) q n hq).symm
  have hcontR : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter01.Entry_1_6_7.continuedRightTerm a b q n) := by
    refine hext.congr ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_6_7.continuedRightTerm
      RNotes.PartII.Chapter01.Entry_1_6_1.extendedLeftTerm
    rw [mul_pow]
  have hptR (n : ℕ) :
      RNotes.qPochhammerInfinity (b * q) q *
          RNotes.PartII.Chapter01.Entry_1_6_7.literalRightTerm a b q n =
        RNotes.PartII.Chapter01.Entry_1_6_7.continuedRightTerm a b q n := by
    have hsplit := RNotes.qPochhammerInfinity_eq_finite_mul_shift (b * q) q hq n
    have hqden := RNotes.finiteEulerPochhammer_ne_zero q hq n
    have hbden := hden n
    rw [hsplit]
    unfold RNotes.PartII.Chapter01.Entry_1_6_7.literalRightTerm
      RNotes.PartII.Chapter01.Entry_1_6_7.continuedRightTerm
    field_simp [hqden, hbden]
  have hsumR : Summable (fun n : ℕ => a ^ n * b ^ n * q ^ (n ^ 2) /
      (qPoch q q n * qPoch (b * q) q n)) := by
    rw [htermR]
    have hg : Summable (fun n : ℕ =>
        RNotes.qPochhammerInfinity (b * q) q *
          RNotes.PartII.Chapter01.Entry_1_6_7.literalRightTerm a b q n) :=
      hcontR.congr fun n => (hptR n).symm
    exact (summable_mul_left_iff hP).mp hg
  have hval : qPochInf a q *
      (∑' n : ℕ, a ^ n / (qPoch q q n * qPoch (b * q) q n)) =
      (∑' n : ℕ, a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (b * q) q n)) := by
    rw [htermL, htermR]
    change qPochInf a q *
      RNotes.PartII.Chapter01.Entry_1_6_7.literalLeftSeries a b q =
      RNotes.PartII.Chapter01.Entry_1_6_7.literalRightSeries a b q
    have hinf : qPochInf a q = RNotes.qPochhammerInfinity a q := rfl
    rw [hinf]
    rw [RNotes.PartII.Chapter01.Entry_1_6_7.regularLocusIdentity a b q hsource hden]
  exact ⟨hsumL, hsumR, hval⟩
