-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_2_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:17.566203+00:00
-- url     : https://prove2.me/submissions/02913dc6-4dc3-4b42-b3cd-d288bf6bd394

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_e9.hex_d8.Def_RNotes_PartII_Chapter02_Entry_2_2_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_2_2_4`

Title: A limiting transformation with cubic quadratic exponent.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.2.4, p. 46.
Follows from: `RNotes.PartII.Chapter02.Entry_2_2_4.correctedIdentity`. rnote proves the identity for all a, b and norm q < 1; it is the specialization of Entry 2.2.3 with first parameter 0. The exponent n(3n+1)/2 equals rnote's sourceExponent (lemma sourceExponent_eq_printed).
Difference: Summability of the two series is not exported; same route as for entry_2_2_3.
Difference: The node has HasSum and Multipliable packaging not stated in rnote.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-a * q) * q ^ n) * q ^ k)) ∧
    (∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-b * q) * q ^ n) * q ^ k)) ∧
    ∃ s : ℂ,
      HasSum (fun n : ℕ =>
        qPochInf ((-b * q) * q ^ n) q *
          a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n) s ∧
      HasSum (fun n : ℕ =>
        qPochInf ((-a * q) * q ^ n) q *
          qPochInf ((-b * q) * q ^ n) q *
          (-1 : ℂ) ^ n * (a * b) ^ n *
          q ^ (n * (3 * n + 1) / 2) / qPoch q q n) s := by
  have hq' : RNotes.PartII.Chapter02.Entry_2_2_4.chapterDomain q := hq
  have hqPoch : ∀ (x y : ℂ) (n : ℕ), qPoch x y n = RNotes.Upstream.finiteQPoch x y n := by
    intro x y n
    rw [qPoch, RNotes.finiteQPoch_eq_prod_range]
  -- The two infinite products converge, hence are multipliable.
  have hA : ∀ n : ℕ, Multipliable (fun k : ℕ => 1 - ((-a * q) * q ^ n) * q ^ k) := by
    intro n
    exact (RNotes.qPochhammer_converges ((-a * q) * q ^ n) q hq).multipliable
  have hB : ∀ n : ℕ, Multipliable (fun k : ℕ => 1 - ((-b * q) * q ^ n) * q ^ k) := by
    intro n
    exact (RNotes.qPochhammer_converges ((-b * q) * q ^ n) q hq).multipliable
  refine ⟨hA, hB, ?_⟩
  -- Uniform bounds for the shifted infinite products and the Euler denominators.
  obtain ⟨C, hC0, hC⟩ :=
    RNotes.PartII.Chapter02.Entry_2_2_3.exists_cTail_norm_bound b q hq'
  obtain ⟨C2, hC20, hC2⟩ :=
    RNotes.PartII.Chapter02.Entry_2_2_3.exists_cTail_norm_bound a q hq'
  obtain ⟨E, hE⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq'
      (RNotes.eulerPochhammerInfinity_ne_zero q hq')
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  -- The node's left summand is rnote's corrected left summand.
  have hleftTerm : ∀ n : ℕ,
      qPochInf ((-b * q) * q ^ n) q * a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n
        = RNotes.PartII.Chapter02.Entry_2_2_4.leftCorrectedTerm a b q n := by
    intro n
    rw [RNotes.PartII.Chapter02.Entry_2_2_4.leftCorrectedTerm,
      RNotes.PartII.Chapter02.Entry_2_2_3.leftExtendedTerm]
    have hnum : RNotes.PartII.Chapter02.Entry_2_2_3.leftNumerator 0 a q n = a ^ n := by
      unfold RNotes.PartII.Chapter02.Entry_2_2_3.leftNumerator
      rw [zero_mul]
      exact RNotes.PartII.Chapter01.Entry_1_4_6.scaledFinitePoch_zero_second a q n
    rw [hnum, hqPoch]
    simp only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
      RNotesQseries.triangular]
  -- The node's right summand is rnote's corrected right summand.
  have hrightTerm : ∀ n : ℕ,
      qPochInf ((-a * q) * q ^ n) q * qPochInf ((-b * q) * q ^ n) q *
          (-1 : ℂ) ^ n * (a * b) ^ n * q ^ (n * (3 * n + 1) / 2) / qPoch q q n
        = RNotes.PartII.Chapter02.Entry_2_2_4.rightCorrectedTerm a b q n := by
    intro n
    rw [RNotes.PartII.Chapter02.Entry_2_2_4.rightCorrectedTerm,
      RNotes.PartII.Chapter02.Entry_2_2_3.rightExtendedTerm]
    have hnum : RNotes.PartII.Chapter02.Entry_2_2_3.rightNumerator 0 a b q n =
        (-(a * b)) ^ n * q ^ (RNotesQseries.triangular n - n) := by
      unfold RNotes.PartII.Chapter02.Entry_2_2_3.rightNumerator
      exact RNotes.PartII.Chapter01.Entry_1_7_2.scaledFinitePoch_zero_left (-(a * b)) q n
    have hsign : (-1 : ℂ) ^ n * (a * b) ^ n = (-(a * b)) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    have hexp : RNotesQseries.triangular n - n + (n ^ 2 + n) =
        n * (3 * n + 1) / 2 := by
      have hback : RNotesQseries.triangular n - n =
          RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular n := by
        have h := RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular_add n
        omega
      rw [hback]
      exact RNotes.PartII.Chapter02.Entry_2_2_4.sourceExponent_eq_printed n
    rw [hnum, hqPoch]
    have hpow : q ^ (RNotesQseries.triangular n - n) * q ^ (n ^ 2 + n) =
        q ^ (n * (3 * n + 1) / 2) := by
      rw [← pow_add, hexp]
    simp only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
      RNotesQseries.triangular]
    congr 1
    calc
      RNotes.qPochhammerInfinity (-a * q * q ^ n) q *
            RNotes.qPochhammerInfinity (-b * q * q ^ n) q * (-1) ^ n *
            (a * b) ^ n * q ^ (n * (3 * n + 1) / 2)
          = RNotes.qPochhammerInfinity (-a * q * q ^ n) q *
            RNotes.qPochhammerInfinity (-b * q * q ^ n) q *
              ((-1) ^ n * (a * b) ^ n) * q ^ (n * (3 * n + 1) / 2) := by ring
      _ = RNotes.qPochhammerInfinity (-a * q * q ^ n) q *
            RNotes.qPochhammerInfinity (-b * q * q ^ n) q * (-(a * b)) ^ n *
            q ^ (n * (3 * n + 1) / 2) := by rw [hsign]
      _ = RNotes.qPochhammerInfinity (-a * q * q ^ n) q *
            RNotes.qPochhammerInfinity (-b * q * q ^ n) q * (-(a * b)) ^ n *
            (q ^ (RNotesQseries.triangular n - n) * q ^ (n ^ 2 + n)) := by
              rw [hpow]
      _ = RNotes.qPochhammerInfinity (-a * q * q ^ n) q *
            RNotes.qPochhammerInfinity (-b * q * q ^ n) q *
              ((-(a * b)) ^ n * q ^ (RNotesQseries.triangular n - n)) *
            q ^ (n ^ 2 + n) := by ring
  -- Summability of the node's left series.
  have hsumL : Summable (fun n : ℕ =>
      qPochInf ((-b * q) * q ^ n) q * a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n) := by
    have hmajor : Summable (fun n : ℕ =>
        (C * E) * (‖a‖ ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
        ‖a‖ q (norm_nonneg a) hq').mul_left (C * E)
    apply hmajor.of_norm_bounded
    intro n
    have hCn : ‖qPochInf ((-b * q) * q ^ n) q‖ ≤ C := by
      simpa only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor] using hC n
    have hEn : ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤ E := hE n
    simp only [hqPoch q q n, div_eq_mul_inv, norm_mul, norm_pow,
      RNotesQseries.triangular]
    calc
      ‖qPochInf ((-b * q) * q ^ n) q‖ * ‖a‖ ^ n *
          ‖q‖ ^ (n * (n + 1) / 2) *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖
          ≤ C * ‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2) * E := by
        gcongr
      _ = (C * E) * (‖a‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2)) := by ring
  -- The cubic exponent dominates the triangular one.
  have hexp_le : ∀ n : ℕ, RNotesQseries.triangular n ≤ n * (3 * n + 1) / 2 := by
    intro n
    have htri := RNotesQseries.two_mul_triangular n
    have heven : 2 ∣ n * (3 * n + 1) := by
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · subst n
        refine ⟨k * (3 * (2 * k) + 1), ?_⟩
        ring
      · subst n
        refine ⟨(2 * k + 1) * (3 * k + 2), ?_⟩
        ring
    have hprinted : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) :=
      Nat.mul_div_cancel' heven
    nlinarith
  -- Summability of the node's right series.
  have hsumR : Summable (fun n : ℕ =>
      qPochInf ((-a * q) * q ^ n) q * qPochInf ((-b * q) * q ^ n) q *
        (-1 : ℂ) ^ n * (a * b) ^ n * q ^ (n * (3 * n + 1) / 2) / qPoch q q n) := by
    have hmajor : Summable (fun n : ℕ =>
        (C2 * C * E) * (‖a * b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
        ‖a * b‖ q (norm_nonneg (a * b)) hq').mul_left (C2 * C * E)
    apply hmajor.of_norm_bounded
    intro n
    have hC2n : ‖qPochInf ((-a * q) * q ^ n) q‖ ≤ C2 := by
      simpa only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor] using hC2 n
    have hCn : ‖qPochInf ((-b * q) * q ^ n) q‖ ≤ C := by
      simpa only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor] using hC n
    have hEn : ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤ E := hE n
    have hqpow_le : ‖q‖ ^ (n * (3 * n + 1) / 2) ≤
        ‖q‖ ^ RNotesQseries.triangular n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (hexp_le n)
    simp only [hqPoch q q n, div_eq_mul_inv, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, mul_one, RNotesQseries.triangular]
    have hAB : ‖qPochInf (-a * q * q ^ n) q‖ * ‖qPochInf (-b * q * q ^ n) q‖ ≤ C2 * C :=
      mul_le_mul hC2n hCn (norm_nonneg _) hC20
    have hX : 0 ≤ (‖a‖ * ‖b‖) ^ n := by positivity
    have h1 : ‖qPochInf (-a * q * q ^ n) q‖ * ‖qPochInf (-b * q * q ^ n) q‖ *
        (‖a‖ * ‖b‖) ^ n ≤ C2 * C * (‖a‖ * ‖b‖) ^ n :=
      mul_le_mul_of_nonneg_right hAB hX
    have h2 : ‖qPochInf (-a * q * q ^ n) q‖ * ‖qPochInf (-b * q * q ^ n) q‖ *
        (‖a‖ * ‖b‖) ^ n * ‖q‖ ^ (n * (3 * n + 1) / 2) ≤
        C2 * C * (‖a‖ * ‖b‖) ^ n * ‖q‖ ^ (n * (n + 1) / 2) :=
      mul_le_mul h1 hqpow_le (pow_nonneg (norm_nonneg _) _)
        (mul_nonneg (mul_nonneg hC20 hC0) hX)
    have h3 : ‖qPochInf (-a * q * q ^ n) q‖ * ‖qPochInf (-b * q * q ^ n) q‖ *
        (‖a‖ * ‖b‖) ^ n * ‖q‖ ^ (n * (3 * n + 1) / 2) *
        ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤
        C2 * C * (‖a‖ * ‖b‖) ^ n * ‖q‖ ^ (n * (n + 1) / 2) * E :=
      mul_le_mul h2 hEn (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hC20 hC0) hX) (pow_nonneg (norm_nonneg _) _))
    calc
      ‖qPochInf (-a * q * q ^ n) q‖ * ‖qPochInf (-b * q * q ^ n) q‖ *
          (‖a‖ * ‖b‖) ^ n * ‖q‖ ^ (n * (3 * n + 1) / 2) *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖
          ≤ C2 * C * (‖a‖ * ‖b‖) ^ n * ‖q‖ ^ (n * (n + 1) / 2) * E := h3
      _ = (C2 * C * E) * ((‖a‖ * ‖b‖) ^ n * ‖q‖ ^ (n * (n + 1) / 2)) := by ring
  -- The corrected identity gives a common sum.
  refine ⟨∑' n : ℕ,
      qPochInf ((-b * q) * q ^ n) q * a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n,
    hsumL.hasSum, ?_⟩
  have hid := RNotes.PartII.Chapter02.Entry_2_2_4.correctedIdentity a b q hq'
  rw [RNotes.PartII.Chapter02.Entry_2_2_4.correctedStatement] at hid
  have hts : (∑' n : ℕ,
        qPochInf ((-b * q) * q ^ n) q * a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n)
      = ∑' n : ℕ,
        qPochInf ((-a * q) * q ^ n) q * qPochInf ((-b * q) * q ^ n) q *
          (-1 : ℂ) ^ n * (a * b) ^ n * q ^ (n * (3 * n + 1) / 2) / qPoch q q n := by
    rw [tsum_congr hleftTerm, tsum_congr hrightTerm]
    exact hid
  rw [hts]
  exact hsumR.hasSum
