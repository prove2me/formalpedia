-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_5_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:54:45.373336+00:00
-- url     : https://prove2.me/submissions/4f4a7f06-0a1e-4fa7-a6e4-d00040d989b9

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_2c.hex_1b.Def_RNotes_PartII_Chapter01_Entry_1_4_14
import Definitions.hex_11.hex_eb.Def_RNotes_PartII_Chapter01_Entry_1_5_2
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_5_2`

Title: Quartic and quadratic series transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.5.2, p. 23, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_5_2.regularLocusIdentity`. `Entry_1_5_2.regularLocusIdentity` under ‖q‖<1 and (a*q;q^2)_n ≠ 0 for all n (the node's ha) states sum a^(2n) q^(4n^2)/(q^4;q^4)_n = (a*q;q^2)_infty * sum a^n q^(n^2)/((q^2;q^2)_n (a*q;q^2)_n).
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). Only `doubleTerm_summable` is standalone.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ j : ℕ, a * q ^ (2 * j + 1) ≠ 1) :
    Summable (fun n : ℕ => a ^ (2 * n) * q ^ (4 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) ∧
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (a * q) (q ^ 2) n)) ∧
    (∑' n : ℕ, a ^ (2 * n) * q ^ (4 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) =
      qPochInf (a * q) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (a * q) (q ^ 2) n)) := by
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := RNotes.PartII.Chapter01.Entry_1_4_14.norm_q_four_lt_one q hq
  have htermL : (fun n : ℕ => a ^ (2 * n) * q ^ (4 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n)
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_5_2.leftTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_5_2.leftTerm
    rfl
  have htermR : (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (a * q) (q ^ 2) n))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_5_2.literalRightTerm a q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_5_2.literalRightTerm
    rfl
  have hden : RNotes.PartII.Chapter01.Entry_1_5_2.DenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (2 * k + 1) = 1 := by
      have hmul : a * q ^ (2 * k + 1) = (a * q) * (q ^ 2) ^ k := by
        rw [show (q ^ 2) ^ k = q ^ (2 * k) by rw [pow_mul]]
        rw [pow_add]
        ring
      rw [hmul, h]
    exact ha k h'
  let K1 : ℝ := ‖a‖ ^ 2 + 1
  have hK1 : 0 ≤ K1 := by
    dsimp [K1]
    positivity
  have hbase0L : Summable (fun n : ℕ =>
      K1 ^ n * (‖q‖ ^ 4) ^ RNotesQseries.triangular n) :=
    (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K1 (q ^ 4) hK1 hq4).congr
      fun n => by simp only [norm_pow]
  have htri_le (n : ℕ) : RNotesQseries.triangular n ≤ n ^ 2 := by
    have h2 : 2 * RNotesQseries.triangular n ≤ 2 * n ^ 2 := by
      rw [RNotesQseries.two_mul_triangular]
      nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  have hterm_leL (n : ℕ) : ‖a‖ ^ (2 * n) * ‖q‖ ^ (4 * n ^ 2) ≤
      K1 ^ n * (‖q‖ ^ 4) ^ RNotesQseries.triangular n := by
    have h1 : ‖a‖ ^ (2 * n) ≤ K1 ^ n := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by dsimp [K1]; linarith) n
    have htri4 : 4 * RNotesQseries.triangular n ≤ 4 * n ^ 2 := by
      nlinarith [htri_le n]
    have h2 : ‖q‖ ^ (4 * n ^ 2) ≤ ‖q‖ ^ (4 * RNotesQseries.triangular n) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le htri4
    have h2' : ‖q‖ ^ (4 * n ^ 2) ≤
        (‖q‖ ^ 4) ^ RNotesQseries.triangular n := by
      simpa [pow_mul] using h2
    exact mul_le_mul h1 h2' (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK1 n)
  have hsumL : Summable (fun n : ℕ =>
      a ^ (2 * n) * q ^ (4 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) := by
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 4) (q ^ 4) hq4
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 4) hq4)
    have hbase : Summable (fun n : ℕ =>
        D * (K1 ^ n * (‖q‖ ^ 4) ^ RNotesQseries.triangular n)) :=
      hbase0L.mul_left D
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      ‖a‖ ^ (2 * n) * ‖q‖ ^ (4 * n ^ 2) *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹‖
          ≤ (K1 ^ n * (‖q‖ ^ 4) ^ RNotesQseries.triangular n) * D :=
            mul_le_mul (hterm_leL n) (hD n) (norm_nonneg _)
              (mul_nonneg (pow_nonneg hK1 n) (pow_nonneg (pow_nonneg (norm_nonneg q) 4) _))
      _ = D * (K1 ^ n * (‖q‖ ^ 4) ^ RNotesQseries.triangular n) := by ring
  let K2 : ℝ := ‖a‖ + 1
  have hK2 : 0 ≤ K2 := by
    dsimp [K2]
    positivity
  have hbase0R : Summable (fun n : ℕ =>
      K2 ^ n * ‖q‖ ^ RNotesQseries.triangular n) :=
    (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular K2 q hK2 hq).congr
      fun n => by simp only [norm_pow]
  have hterm_leR (n : ℕ) : ‖a‖ ^ n * ‖q‖ ^ (n ^ 2) ≤
      K2 ^ n * ‖q‖ ^ RNotesQseries.triangular n := by
    have h1 : ‖a‖ ^ n ≤ K2 ^ n :=
      pow_le_pow_left₀ (norm_nonneg a) (by dsimp [K2]; linarith) n
    have h2 : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ (RNotesQseries.triangular n) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (htri_le n)
    exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK2 n)
  have hsumR : Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (a * q) (q ^ 2) n)) := by
    obtain ⟨D1, hD1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2
        (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
    obtain ⟨D2, hD2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (a * q) (q ^ 2) hq2
        (RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) (q ^ 2) hq2 hden)
    have hbase : Summable (fun n : ℕ =>
        (D1 * D2) * (K2 ^ n * ‖q‖ ^ RNotesQseries.triangular n)) :=
      hbase0R.mul_left (D1 * D2)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
    calc
      ‖a‖ ^ n * ‖q‖ ^ n ^ 2 *
          (‖(RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n)⁻¹‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖)
          ≤ (K2 ^ n * ‖q‖ ^ RNotesQseries.triangular n) * (D2 * D1) :=
            mul_le_mul (hterm_leR n)
              (mul_le_mul (hD2 n) (hD1 n) (norm_nonneg _)
                ((norm_nonneg _).trans (hD2 0)))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hK2 n) (pow_nonneg (norm_nonneg q) _))
      _ = (D1 * D2) * (K2 ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have hval : (∑' n : ℕ, a ^ (2 * n) * q ^ (4 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) =
      qPochInf (a * q) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (a * q) (q ^ 2) n)) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_5_2.leftSeries a q =
      qPochInf (a * q) (q ^ 2) *
        RNotes.PartII.Chapter01.Entry_1_5_2.literalRightSeries a q
    have hinf : qPochInf (a * q) (q ^ 2) =
        RNotes.qPochhammerInfinity (a * q) (q ^ 2) := rfl
    rw [hinf]
    exact RNotes.PartII.Chapter01.Entry_1_5_2.regularLocusIdentity a q hq hden
  exact ⟨hsumL, hsumR, hval⟩
