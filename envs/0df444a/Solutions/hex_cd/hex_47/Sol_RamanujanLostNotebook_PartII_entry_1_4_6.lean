-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_4_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:40.418401+00:00
-- url     : https://prove2.me/submissions/064ad93b-5e7f-45ce-865c-d8c35a86b451

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_4_6`

Title: Corrected even and odd quadratic decomposition.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.6, p. 15, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_4_6.identity`. `Entry_1_4_6.identity` on the whole chapter domain ‖q‖<1 (all complex a) states (-a*q;q)_infty/(-q;q)_infty * left = first - a * second, with the node's three series. Proved by Heine-type argument locally and complex-analytic continuation in a.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Exponent (-q)^((n+1)(n+2)/2) is `(-q)^(triangular (n+1))`, identical.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). Entry_1_4_6.lean has no standalone summability theorem for the three printed series (only internal bounds used for the entire-function argument).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (a * q) q n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
      Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
        q ^ (2 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) ∧
      Summable (fun n : ℕ => qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
        (-q) ^ ((n + 1) * (n + 2) / 2) / qPoch (-q) (-q) n) ∧
      qPochInf (-(a * q)) q / qPochInf (-q) q *
          (∑' n : ℕ, qPoch (a * q) q n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) =
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
            q ^ (2 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) -
          a * (∑' n : ℕ, qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
            (-q) ^ ((n + 1) * (n + 2) / 2) / qPoch (-q) (-q) n) := by
  have htermL : (fun n : ℕ => qPoch (a * q) q n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_6.leftTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_6.leftTerm
    rfl
  have htermF : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
      q ^ (2 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_6.firstRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_6.firstRightTerm
    rfl
  have htermS : (fun n : ℕ => qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
      (-q) ^ ((n + 1) * (n + 2) / 2) / qPoch (-q) (-q) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_4_6.secondRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_4_6.secondRightTerm
    rw [RNotesQseries.triangular]
  have hsource : RNotes.PartII.Chapter01.Entry_1_4_6.sourceDomain q := hq
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_6.norm_q_four_lt_one q hsource
  have hneg : ‖-q‖ < 1 := by simpa using hq
  have htri_le_sq (n : ℕ) : RNotesQseries.triangular n ≤ n ^ 2 := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have htri_le_2sq (n : ℕ) : RNotesQseries.triangular n ≤ 2 * n ^ 2 := by
    have h2 := RNotesQseries.two_mul_triangular n
    nlinarith [Nat.zero_le n]
  have htri_mono (m : ℕ) : RNotesQseries.triangular m ≤
      RNotesQseries.triangular (m + 1) := by
    have h1 := RNotesQseries.two_mul_triangular m
    have h2 := RNotesQseries.two_mul_triangular (m + 1)
    nlinarith [Nat.zero_le m]
  have hsumL : Summable (fun n : ℕ => qPoch (a * q) q n * q ^ (n ^ 2) /
      qPoch (q ^ 2) (q ^ 2) n) := by
    rw [htermL]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q) q hq
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hbase0 : Summable (fun n : ℕ => (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular 1 q zero_le_one hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ => (C * D) * ((1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_6.leftTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow]
    have hqpow : ‖q‖ ^ (n ^ 2) ≤ (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n := by
      simpa [one_pow] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_sq n)
    have h1 : ‖RNotes.Upstream.finiteQPoch (a * q) q n‖ * ‖q‖ ^ (n ^ 2) ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hqpow (pow_nonneg (norm_nonneg q) _) hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a * q) q n‖ * ‖q‖ ^ (n ^ 2) *
        ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
      mul_le_mul h1 (hD n) (norm_nonneg _)
        (mul_nonneg hC0 (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg q) _)))
    convert h2 using 1 <;> ring
  have hsumF : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
      q ^ (2 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) := by
    rw [htermF]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a ^ 2 * q ^ 2) (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 4) (q ^ 4) hq4
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 4) hq4)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hbase0 : Summable (fun n : ℕ => (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular 1 q zero_le_one hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ => (C * D) * ((1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_6.firstRightTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
    have hqpow : ‖q‖ ^ (2 * n ^ 2) ≤ (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n := by
      simpa [one_pow] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le_2sq n)
    have h1 : ‖RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n)‖ *
        ‖q‖ ^ (2 * n ^ 2) ≤ C * ((1 : ℝ) ^ n *
          ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC (2 * n)) hqpow (pow_nonneg (norm_nonneg q) _) hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n)‖ *
        ‖q‖ ^ (2 * n ^ 2) * ‖(RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹‖ ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
      mul_le_mul h1 (hD n) (norm_nonneg _)
        (mul_nonneg hC0 (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg q) _)))
    convert h2 using 1 <;> ring
  have hsumS : Summable (fun n : ℕ => qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
      (-q) ^ ((n + 1) * (n + 2) / 2) / qPoch (-q) (-q) n) := by
    rw [htermS]
    obtain ⟨C, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a ^ 2 * q ^ 2) (q ^ 2) hq2
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-q) (-q) hneg
        (RNotes.eulerPochhammerInfinity_ne_zero (-q) hneg)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hbase0 : Summable (fun n : ℕ => (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular 1 q zero_le_one hq).congr
        fun n => by simp only [norm_pow]
    have hbase : Summable (fun n : ℕ => (C * D) * ((1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0.mul_left (C * D)
    refine hbase.of_norm_bounded ?_
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_4_6.secondRightTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg]
    have hqpow : ‖q‖ ^ RNotesQseries.triangular (n + 1) ≤ (1 : ℝ) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n := by
      simpa [one_pow] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_mono n)
    have h1 : ‖RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n‖ *
        ‖q‖ ^ RNotesQseries.triangular (n + 1) ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
      mul_le_mul (hC n) hqpow (pow_nonneg (norm_nonneg q) _) hC0
    have h2 : ‖RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n‖ *
        ‖q‖ ^ RNotesQseries.triangular (n + 1) *
        ‖(RNotes.Upstream.finiteQPoch (-q) (-q) n)⁻¹‖ ≤
        C * ((1 : ℝ) ^ n * ‖q‖ ^ RNotesQseries.triangular n) * D :=
      mul_le_mul h1 (hD n) (norm_nonneg _)
        (mul_nonneg hC0 (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg q) _)))
    convert h2 using 1 <;> ring
  have hval : qPochInf (-(a * q)) q / qPochInf (-q) q *
        (∑' n : ℕ, qPoch (a * q) q n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
          q ^ (2 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) -
        a * (∑' n : ℕ, qPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
          (-q) ^ ((n + 1) * (n + 2) / 2) / qPoch (-q) (-q) n) := by
    rw [htermL, htermF, htermS]
    rw [show (-(a * q) : ℂ) = -a * q by ring]
    change RNotes.PartII.Chapter01.Entry_1_4_6.statement a q
    exact RNotes.PartII.Chapter01.Entry_1_4_6.identity a q hsource
  exact ⟨hsumL, hsumF, hsumS, hval⟩
