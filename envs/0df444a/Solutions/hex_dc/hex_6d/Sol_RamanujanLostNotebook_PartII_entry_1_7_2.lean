-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:30:55.038281+00:00
-- url     : https://prove2.me/submissions/70e31308-1047-48fd-a523-951351c85b82

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_b4.hex_af.Def_RNotes_PartII_Chapter01_Entry_1_7_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_2`

Title: Mixed-base alternating transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.2, p. 29, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_2.regularLocusIdentity`. `Entry_1_7_2.regularLocusIdentity` under sourceDomain b q (‖q‖<1, ‖b‖<1), b≠0 and (a*q;q^2)_(n+1) ≠ 0 (the node's ha) states literalLeftSeries = literalRightSeries, the node's equation; summability of the right series is `literalRightTerm_summable`.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
Difference: Node's ha: a*q^(2j+1) ≠ 1 is rnote's `LeftDenominatorAdmissible a q`.
Difference: Summability of the series is a separate conjunct in the node; rnote proves it as standalone lemmas only in part (see note). For the left series no standalone lemma.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ha : ∀ j : ℕ, a * q ^ (2 * j + 1) ≠ 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) q n * qPoch (-a * q / b) q n * b ^ n /
      qPoch (a * q) (q ^ 2) (n + 1)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-a * q / b) q n * b ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (-b) q (n + 1)) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (-q) q n * qPoch (-a * q / b) q n * b ^ n /
        qPoch (a * q) (q ^ 2) (n + 1)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (-a * q / b) q n * b ^ n * q ^ (n * (n + 1) / 2) /
        qPoch (-b) q (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter01.Entry_1_7_2.norm_sq_lt_one q hq
  have htermL : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) q n *
      qPoch (-a * q / b) q n * b ^ n / qPoch (a * q) (q ^ 2) (n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_2.literalLeftTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_2.literalLeftTerm
    rfl
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-a * q / b) q n * b ^ n *
      q ^ (n * (n + 1) / 2) / qPoch (-b) q (n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_2.literalRightTerm a b q n := by
    funext n
    simp only [qPoch_eq_finiteQPoch]
    unfold RNotes.PartII.Chapter01.Entry_1_7_2.literalRightTerm
    rw [RNotesQseries.triangular]
  have hsource : RNotes.PartII.Chapter01.Entry_1_7_2.sourceDomain b q := ⟨hq, hb⟩
  have hden : RNotes.PartII.Chapter01.Entry_1_7_2.LeftDenominatorAdmissible a q := by
    intro n
    apply RNotes.finiteQPoch_ne_zero_of_factors
    intro k
    rw [RNotes.qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro h
    have h' : a * q ^ (2 * k + 1) = 1 := by
      have hmul : a * q * (q ^ 2) ^ k = a * q ^ (2 * k + 1) := by
        rw [← pow_mul, pow_succ]
        ring
      rw [← hmul, h]
    exact ha k h'
  have hsumL : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) q n *
      qPoch (-a * q / b) q n * b ^ n / qPoch (a * q) (q ^ 2) (n + 1)) := by
    obtain ⟨C1, hC1⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
    obtain ⟨C2, hC2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-a * q / b) q hq
    have hdenAll : ∀ k : ℕ, RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) k ≠ 0 := by
      intro k
      cases k with
      | zero => simp
      | succ n => exact hden n
    have hinf : RNotes.qPochhammerInfinity (a * q) (q ^ 2) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) (q ^ 2) hq2 hdenAll
    obtain ⟨D, hD⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        (a * q) (q ^ 2) hq2 hinf
    have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
    have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
    have hbase : Summable (fun n : ℕ => (C1 * C2 * D) * ‖b‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left (C1 * C2 * D)
    refine hbase.of_norm_bounded ?_
    intro n
    simp only [qPoch_eq_finiteQPoch, div_eq_mul_inv, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖RNotes.Upstream.finiteQPoch (-q) q n‖ *
          ‖RNotes.Upstream.finiteQPoch (-a * q / b) q n‖ *
            ‖b‖ ^ n * ‖(RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1))⁻¹‖
          ≤ C1 * C2 * ‖b‖ ^ n * D :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul (hC1 n) (hC2 n) (norm_nonneg _) hC10)
                (le_refl _) (pow_nonneg (norm_nonneg b) n)
                (mul_nonneg hC10 hC20))
              (hD (n + 1)) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC10 hC20) (pow_nonneg (norm_nonneg b) n))
      _ = (C1 * C2 * D) * ‖b‖ ^ n := by ring
  have hsumR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-a * q / b) q n * b ^ n *
      q ^ (n * (n + 1) / 2) / qPoch (-b) q (n + 1)) := by
    rw [htermR]
    exact RNotes.PartII.Chapter01.Entry_1_7_2.literalRightTerm_summable a b q hsource hb0
  have hval : (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (-q) q n *
        qPoch (-a * q / b) q n * b ^ n / qPoch (a * q) (q ^ 2) (n + 1)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (-a * q / b) q n * b ^ n *
        q ^ (n * (n + 1) / 2) / qPoch (-b) q (n + 1)) := by
    rw [htermL, htermR]
    change RNotes.PartII.Chapter01.Entry_1_7_2.literalLeftSeries a b q =
      RNotes.PartII.Chapter01.Entry_1_7_2.literalRightSeries a b q
    exact RNotes.PartII.Chapter01.Entry_1_7_2.regularLocusIdentity a b q hsource hb0 hden
  exact ⟨hsumL, hsumR, hval⟩
