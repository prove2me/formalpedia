-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_3_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:30:30.031017+00:00
-- url     : https://prove2.me/submissions/60ad4ec3-116d-46cc-8104-d66251534881

import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_45.hex_14.Def_RNotes_PartII_Chapter04_Entry_4_3_7_Limit
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_3_7`

Title: Cleared editorial Bailey interpretation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.7, p. 91, eq. (4.3.1).
Follows from: only in part, from `RNotes.PartII.Chapter04.Entry_4_3_7.entry437_cleared_identity`. rnote proves the cleared form of the editors' interpretation (4.3.1) for ‖q‖<1 and all complex a, b: clearedLeftSeries = clearedRightSeries. The cleared right term equals the node's right summand exactly ((aq;q)_n H435 (1 - a^2 q^(4n+2)) a^n q^(n(5n+1)/2) (b q^(2n+2);q^2)_inf/(q;q)_n), and summable (`Entry_4_3_7.clearedRightTerm_summable`, module
Entry_4_3_7_Recurrence); the cleared left term is (aq;q)_inf times the node's left summand ((-1)^n H435 q^(n(n+1)) (-a q^(2n+1);q)_inf/(q^2;q^2)_n). Hence HasSum for the right series with sum (aq;q)_inf * (node left tsum) follows from tsum_mul_left. Gap: the node's Summable conjunct for the left series follows from `clearedLeftTerm_summable` only when (aq;q)_inf <> 0; for a q^m = 1 it would need re-running the majorant argument without the factor (aq;q)_inf (in rnote
the bound `hpos` for that factor is a separate step, so the re-proof is short).
Difference: node's left summability for all a is stronger than rnote's clearedLeftTerm_summable (which includes the factor (aq;q)_inf and so says nothing when it vanishes).
Difference: H435 a b q n is the polynomial prod_{k<n}(b - a^2 q^(2+2k)), equal to the node's ch04ScaledPoch b (a^2 q^2) (q^2) n.
Difference: rnote states tsum equality; node states HasSum (right) and Summable (left).
-/
namespace RamanujanLostNotebook.PartII

private lemma qPoch_prod_form : ∀ (x y : ℂ) (m : ℕ),
    RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
  intro x y m
  induction m with
  | zero => simp [RNotesQseries.qPoch_zero]
  | succ m ih => rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]

private lemma qPoch_eq_finite : ∀ (x y : ℂ) (m : ℕ),
    qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
  intro x y m
  change qPoch x y m = RNotesQseries.qPoch x y m
  rw [qPoch_prod_form]
  rfl

private lemma qPochInf_eq : ∀ (x y : ℂ),
    qPochInf x y = RNotes.qPochhammerInfinity x y := by
  intro x y
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

private lemma ch04ScaledPoch_eq_H435 (a b q : ℂ) (n : ℕ) :
    ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n =
      RNotes.PartII.Chapter04.Entry_4_3_5.H435 a b q n := by
  simp only [ch04ScaledPoch, RNotes.PartII.Chapter04.Entry_4_3_5.H435,
    RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch]
  apply Finset.prod_congr rfl
  intro k hk
  ring

private lemma ch04ScaledPoch_eq_scaledFinitePoch (a b q : ℂ) (n : ℕ) :
    ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n =
      RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-(a ^ 2 * q ^ 2)) (q ^ 2) n := by
  rw [ch04ScaledPoch_eq_H435]
  rfl

private lemma summable_nodeLeft (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
        q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q /
          qPoch (q ^ 2) (q ^ 2) n) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let R : ℝ := ‖a‖ + 1
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨Ct, hCt0, hCt⟩ :=
    RNotes.PartII.Chapter04.Entry_4_2_16.exists_denominatorTail_norm_bound q hq R hR0
  have hEuler : RNotes.qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hCq 0)
  let K : ℝ := ‖b‖ + ‖a ^ 2 * q ^ 2‖
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  let D : ℝ := Ct * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ => D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hH : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ ≤ K ^ n := by
    rw [ch04ScaledPoch_eq_scaledFinitePoch]
    have h := RNotes.PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
      b (-(a ^ 2 * q ^ 2)) (q ^ 2) hq2 n
    have hbase : ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖ = K := by
      dsimp [K]
      simp only [norm_neg]
    rwa [hbase] at h
  have hneg : ‖qPochInf (-a * q ^ (2 * n + 1)) q‖ ≤ Ct := by
    rw [qPochInf_eq]
    change ‖RNotes.qPochhammerInfinity (-a * q ^ (2 * n + 1)) q‖ ≤ Ct
    have h := hCt a (by dsimp [R]; linarith) (2 * n)
    rwa [← RNotes.PartII.Chapter04.Entry_4_3_7.aNegativeEvenTail_eq_denominatorTail] at h
  have hweight : ‖q‖ ^ (n * (n + 1)) ≤ ‖q‖ ^ (n ^ 2) := by
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hQinv : ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ Cq := by
    rw [qPoch_eq_finite]
    simpa [norm_inv] using hCq n
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hB : 0 ≤ ‖q‖ ^ (n * (n + 1)) := pow_nonneg (norm_nonneg q) _
  have hC : 0 ≤ ‖qPochInf (-a * q ^ (2 * n + 1)) q‖ := norm_nonneg _
  have hE : 0 ≤ ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ := norm_nonneg _
  have hK : 0 ≤ K ^ n := pow_nonneg hK0 n
  have hF : 0 ≤ ‖q‖ ^ (n ^ 2) := pow_nonneg (norm_nonneg q) _
  have hAB : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1)) ≤
      K ^ n * ‖q‖ ^ (n ^ 2) :=
    mul_le_mul hH hweight hB hK
  have hABC : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1)) *
      ‖qPochInf (-a * q ^ (2 * n + 1)) q‖ ≤ (K ^ n * ‖q‖ ^ (n ^ 2)) * Ct :=
    mul_le_mul hAB hneg hC (mul_nonneg hK hF)
  have hABCE : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1)) *
      ‖qPochInf (-a * q ^ (2 * n + 1)) q‖ * ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
      (K ^ n * ‖q‖ ^ (n ^ 2)) * Ct * Cq :=
    mul_le_mul hABC hQinv hE (mul_nonneg (mul_nonneg hK hF) hCt0)
  refine hABCE.trans (le_of_eq ?_)
  simp only [D, norm_pow]
  ring

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n) ∧
    HasSum (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n * q ^ (n * (5 * n + 1) / 2) * qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n)) := by
  have hleft : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n) :=
    summable_nodeLeft a b q hq
  have hrightTerm : ∀ n : ℕ, RNotes.PartII.Chapter04.Entry_4_3_7.clearedRightTerm a b q n =
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
        (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n * q ^ (n * (5 * n + 1) / 2) *
        qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n := by
    intro n
    rw [ch04ScaledPoch_eq_H435]
    simp only [RNotes.PartII.Chapter04.Entry_4_3_7.clearedRightTerm,
      RNotes.PartII.Chapter04.Entry_4_3_5.H435,
      RNotes.PartII.Chapter04.Entry_4_3_5.bTail,
      qPochInf_eq, qPoch_eq_finite]
  have hrightSummable : Summable (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
        (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n * q ^ (n * (5 * n + 1) / 2) *
        qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n) :=
    (RNotes.PartII.Chapter04.Entry_4_3_7.clearedRightTerm_summable a b q hq).congr hrightTerm
  have hright : HasSum (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
        (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n * q ^ (n * (5 * n + 1) / 2) *
        qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n)) := by
    apply (Summable.hasSum_iff hrightSummable).mpr
    have hcleared := RNotes.PartII.Chapter04.Entry_4_3_7.entry437_cleared_identity a b q hq
    have hleftTerm : ∀ n : ℕ, RNotes.PartII.Chapter04.Entry_4_3_7.clearedLeftTerm a b q n =
        qPochInf (a * q) q *
          ((-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) *
            qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n) := by
      intro n
      rw [ch04ScaledPoch_eq_H435]
      simp only [RNotes.PartII.Chapter04.Entry_4_3_7.clearedLeftTerm,
        RNotes.PartII.Chapter04.Entry_4_3_5.H435,
        RNotes.PartII.Chapter04.Entry_4_3_5.aPositiveInfinity,
        RNotes.PartII.Chapter04.Entry_4_3_7.aNegativeEvenTail,
        qPochInf_eq, qPoch_eq_finite]
      ring
    simp only [RNotes.PartII.Chapter04.Entry_4_3_7.clearedStatement,
      RNotes.PartII.Chapter04.Entry_4_3_7.clearedLeftSeries,
      RNotes.PartII.Chapter04.Entry_4_3_7.clearedRightSeries] at hcleared
    rw [show (∑' n : ℕ, RNotes.PartII.Chapter04.Entry_4_3_7.clearedLeftTerm a b q n) =
        ∑' n : ℕ, qPochInf (a * q) q *
          ((-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) *
            qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n) from by
          apply tsum_congr
          intro n
          exact hleftTerm n] at hcleared
    rw [show (∑' n : ℕ, RNotes.PartII.Chapter04.Entry_4_3_7.clearedRightTerm a b q n) =
        ∑' n : ℕ, qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
          (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n * q ^ (n * (5 * n + 1) / 2) *
          qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n from by
          apply tsum_congr
          intro n
          exact hrightTerm n] at hcleared
    rw [tsum_mul_left] at hcleared
    exact hcleared.symm
  exact ⟨hleft, hright⟩
