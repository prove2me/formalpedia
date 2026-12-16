-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_3_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:56.183219+00:00
-- url     : https://prove2.me/submissions/4ae8103f-d3b1-4eb0-b59a-766df37675b7

import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_98.hex_12.Def_RNotes_PartII_Chapter04_Entry_4_3_3_Continuity
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_3_3`

Title: Bailey identity with odd-factor cancellation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.3, p. 90.
Follows from: only in part, from `RNotes.PartII.Chapter04.Entry_4_3_3_Continuity.entry433_identity`. rnote proves leftSeries a b q = rightSeries a b q for ‖q‖<1, (-a q^2;q^2)_n and (-b q^2;q^2)_n nonzero for all n (the node's hregular), for every complex b. leftTerm uses reducedBNumerator b q n = (-b q^(n+1+n%2);q^2)_(n/2) and reducedBDenominator b q n = (-bq^2;q^2)_(n/2), which equal the node's (-b q^(2((n+1)/2)+1);q^2)_(n/2) and (-bq^2;q^2)_(n/2) (checked for
even and odd n); the right term has the homogeneous polynomial H433 = prod_{k<n}(b - a q^(2k+1)) = node's ch04ScaledPoch b (a q) (q^2) n. A literal-reciprocal version for b <> 0 is `Entry_4_3_3.entry_4_3_3`/`entry433_literal_identity`. Only summability is missing.
Difference: Node asks for Summable/HasSum while rnote states equality of tsums; summability of the series is not exported as a standalone theorem for this entry (the majorant bounds are used inside the continuity proofs only), so it would have to be re-proved.
Difference: rnote's printed-display theorem `Entry_4_3_3.entry_4_3_3` (literal denominator (-bq;q)_n, needs b <> 0 and (-bq;q)_n nonzero) is a different, weaker statement than the node; the node matches `entry433_identity` (reduced B-factors, valid also at b = 0).
-/
namespace RamanujanLostNotebook.PartII

open RNotes
open RNotes.PartII.Chapter04.Entry_4_3_3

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

private lemma ch04ScaledPoch_eq_H433 (a b q : ℂ) (n : ℕ) :
    ch04ScaledPoch b (a * q) (q ^ 2) n = H433 a b q n := by
  simp only [ch04ScaledPoch, H433,
    RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch]
  apply Finset.prod_congr rfl
  intro k hk
  ring

private lemma nodeLeft_eq_leftTerm (a b q : ℂ) (n : ℕ) :
    qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n *
        q ^ (n * (n + 1) / 2) /
      (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2))
    = leftTerm a b q n := by
  have hexp : 2 * ((n + 1) / 2) + 1 = n + 1 + n % 2 := by omega
  simp only [leftTerm, reducedBNumerator, reducedBDenominator, qPoch_eq_finite,
    hexp, RNotesQseries.triangular]

private lemma nodeRight_eq_rightTerm (a b q : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * ch04ScaledPoch b (a * q) (q ^ 2) n * qPoch q (q ^ 2) n *
        (1 + a * q ^ (4 * n + 1)) * a ^ (2 * n) * q ^ (4 * n ^ 2 + n) /
      (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) n)
    = rightTerm a b q n := by
  simp only [rightTerm, qPoch_eq_finite, ch04ScaledPoch_eq_H433]

private lemma summable_aClearedLeftTerm (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : BEvenAdmissible b q) :
    Summable (fun n : ℕ => aClearedLeftTerm a b q n) := by
  let R : ℝ := ‖a‖ + 1
  let B : ℝ := 1 + ‖b‖
  let K : ℝ := B * R
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Ca, hCa0, hCa⟩ := exists_aEvenTail_norm_bound q hq R hR0
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bEvenPrefix_inv_norm_bound b q hq hb
  have hCbRed : ∀ n : ℕ, ‖(reducedBDenominator b q n)⁻¹‖ ≤ Cb := by
    intro n
    simpa [reducedBDenominator] using hCb (n / 2)
  let D : ℝ := Ca * Cb
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  let z : ℂ := (K : ℂ) * q
  have hmajor : Summable (fun n : ℕ => D * ‖thetaNatTerm z q n‖) :=
    (summable_thetaNatTerm z q hq).norm.mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have haR : ‖a‖ ≤ R := by dsimp [R]; linarith
  have hnum := norm_reducedBNumerator_le b q hq n
  have hapos : ‖a‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg a) haR n
  have hcore : ‖reducedBNumerator b q n‖ * ‖a‖ ^ n ≤ K ^ n := by
    calc
      _ ≤ B ^ n * R ^ n := mul_le_mul hnum hapos (by positivity) (by positivity)
      _ = K ^ n := by dsimp [B, K]; rw [mul_pow]
  have htheta : K ^ n * ‖q‖ ^ RNotesQseries.triangular n =
      ‖thetaNatTerm z q n‖ := by
    dsimp [z]
    simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hK0, mul_pow, RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add, pow_add]
    ring
  have h1 : (‖reducedBNumerator b q n‖ * ‖a‖ ^ n) *
        ‖q‖ ^ RNotesQseries.triangular n ≤
      K ^ n * ‖q‖ ^ RNotesQseries.triangular n :=
    mul_le_mul_of_nonneg_right hcore (by positivity)
  have h2 : ((‖reducedBNumerator b q n‖ * ‖a‖ ^ n) *
        ‖q‖ ^ RNotesQseries.triangular n) * ‖aEvenTail a q n‖ ≤
      (K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * Ca :=
    mul_le_mul h1 (hCa a haR n) (norm_nonneg _) (by positivity)
  have h3 : (((‖reducedBNumerator b q n‖ * ‖a‖ ^ n) *
        ‖q‖ ^ RNotesQseries.triangular n) * ‖aEvenTail a q n‖) *
        ‖(reducedBDenominator b q n)⁻¹‖ ≤
      ((K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * Ca) * Cb :=
    mul_le_mul h2 (hCbRed n) (norm_nonneg _) (by positivity)
  unfold aClearedLeftTerm
  simp only [norm_mul, norm_pow]
  calc
    _ = (((‖reducedBNumerator b q n‖ * ‖a‖ ^ n) *
          ‖q‖ ^ RNotesQseries.triangular n) *
          ‖aEvenTail a q n‖) * ‖(reducedBDenominator b q n)⁻¹‖ := by ring
    _ ≤ ((K ^ n * ‖q‖ ^ RNotesQseries.triangular n) * Ca) * Cb := h3
    _ = D * ‖thetaNatTerm z q n‖ := by rw [← htheta]; dsimp [D]; ring

private lemma summable_aClearedRightTerm (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : BEvenAdmissible b q) :
    Summable (fun n : ℕ => aClearedRightTerm a b q n) := by
  let R : ℝ := ‖a‖ + 1
  let Bh : ℝ := ‖b‖ + R * ‖q‖
  let K : ℝ := Bh * R ^ 2
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hBh0 : 0 ≤ Bh := by dsimp [Bh]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hq2
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q (q ^ 2) 0)).trans (hCq 0)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bEvenPrefix_inv_norm_bound b q hq hb
  obtain ⟨Ca, hCa0, hCa⟩ := exists_aEvenTail_norm_bound q hq R hR0
  let D : ℝ := (1 + R) * Cq * Cb * Ca
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ => D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have haR : ‖a‖ ≤ R := by dsimp [R]; linarith
  have haq : ‖a * q‖ ≤ R * ‖q‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right haR (norm_nonneg q)
  have hbase : ‖b‖ + ‖a * q‖ ≤ Bh := by dsimp [Bh]; linarith
  have hH : ‖H433 a b q n‖ ≤ Bh ^ n :=
    (norm_H433_le a b q hq n).trans (pow_le_pow_left₀ (by positivity) hbase n)
  have hapow : ‖a‖ ^ (2 * n) ≤ (R ^ 2) ^ n := by
    calc
      _ ≤ R ^ (2 * n) := pow_le_pow_left₀ (norm_nonneg a) haR (2 * n)
      _ = (R ^ 2) ^ n := by rw [pow_mul]
  have hcore : ‖H433 a b q n‖ * ‖a‖ ^ (2 * n) ≤ K ^ n := by
    calc
      _ ≤ Bh ^ n * (R ^ 2) ^ n :=
        mul_le_mul hH hapow (by positivity) (by positivity)
      _ = K ^ n := by dsimp [K]; rw [mul_pow]
  have hqdecay : ‖q‖ ^ (4 * n ^ 2 + n) ≤ ‖q‖ ^ (n ^ 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hqpow : ‖q‖ ^ (4 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have haqpow : ‖a‖ * ‖q‖ ^ (4 * n + 1) ≤ R := by
    calc
      _ ≤ R * 1 := mul_le_mul haR hqpow (by positivity) (by positivity)
      _ = R := by ring
  have hfactor : ‖1 + a * q ^ (4 * n + 1)‖ ≤ 1 + R := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (4 * n + 1)‖ := norm_add_le _ _
      _ = 1 + ‖a‖ * ‖q‖ ^ (4 * n + 1) := by
        rw [norm_one, norm_mul, norm_pow]
      _ ≤ 1 + R := by simpa [add_comm] using add_le_add_left haqpow 1
  have h1 : (‖H433 a b q n‖ * ‖a‖ ^ (2 * n)) * ‖q‖ ^ (4 * n ^ 2 + n) ≤
      K ^ n * ‖q‖ ^ (n ^ 2) :=
    mul_le_mul hcore hqdecay (by positivity) (by positivity)
  have h2 : ((‖H433 a b q n‖ * ‖a‖ ^ (2 * n)) * ‖q‖ ^ (4 * n ^ 2 + n)) *
        ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ ≤
      (K ^ n * ‖q‖ ^ (n ^ 2)) * Cq :=
    mul_le_mul h1 (hCq n) (norm_nonneg _) (by positivity)
  have h3 : (((‖H433 a b q n‖ * ‖a‖ ^ (2 * n)) * ‖q‖ ^ (4 * n ^ 2 + n)) *
        ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖) *
        ‖1 + a * q ^ (4 * n + 1)‖ ≤
      ((K ^ n * ‖q‖ ^ (n ^ 2)) * Cq) * (1 + R) :=
    mul_le_mul h2 hfactor (norm_nonneg _) (by positivity)
  have h4 : ((((‖H433 a b q n‖ * ‖a‖ ^ (2 * n)) * ‖q‖ ^ (4 * n ^ 2 + n)) *
        ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖) *
        ‖1 + a * q ^ (4 * n + 1)‖) *
        ‖(RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹‖ ≤
      (((K ^ n * ‖q‖ ^ (n ^ 2)) * Cq) * (1 + R)) * Cb :=
    mul_le_mul h3 (hCb n) (norm_nonneg _) (by positivity)
  have h5 : (((((‖H433 a b q n‖ * ‖a‖ ^ (2 * n)) * ‖q‖ ^ (4 * n ^ 2 + n)) *
        ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖) *
        ‖1 + a * q ^ (4 * n + 1)‖) *
        ‖(RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹‖) *
        ‖aEvenTail a q n‖ ≤
      ((((K ^ n * ‖q‖ ^ (n ^ 2)) * Cq) * (1 + R)) * Cb) * Ca :=
    mul_le_mul h4 (hCa a haR n) (norm_nonneg _) (by positivity)
  unfold aClearedRightTerm entry433RightCore
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  calc
    _ = (((((‖H433 a b q n‖ * ‖a‖ ^ (2 * n)) * ‖q‖ ^ (4 * n ^ 2 + n)) *
          ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖) *
          ‖1 + a * q ^ (4 * n + 1)‖) *
          ‖(RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n)⁻¹‖) *
          ‖aEvenTail a q n‖ := by ring
    _ ≤ ((((K ^ n * ‖q‖ ^ (n ^ 2)) * Cq) * (1 + R)) * Cb) * Ca := h5
    _ = D * (K ^ n * ‖q‖ ^ (n ^ 2)) := by dsimp [D]; ring

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open RNotes.PartII.Chapter04.Entry_4_3_3
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1)
    (hregular : (∀ k : ℕ, 1 + a * q ^ (2 * k + 2) ≠ 0) ∧ (∀ k : ℕ, 1 + b * q ^ (2 * k + 2) ≠ 0)) :
    Summable (fun n : ℕ =>
      qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2))) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a * q) (q ^ 2) n * qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (2 * n) * q ^ (4 * n ^ 2 + n) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) n))
      ((∑' n : ℕ,
        qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2)))) := by
  have haEven : AEvenAdmissible a q := by
    intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    change 1 - (-a * q ^ 2) * (q ^ 2) ^ k ≠ 0
    have h := hregular.1 k
    rw [show 1 - (-a * q ^ 2) * (q ^ 2) ^ k = 1 + a * q ^ (2 * k + 2) by
      rw [← pow_mul, show 2 * k + 2 = 2 + 2 * k by omega, pow_add]
      ring]
    exact h
  have hbEven : BEvenAdmissible b q := by
    intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    change 1 - (-b * q ^ 2) * (q ^ 2) ^ k ≠ 0
    have h := hregular.2 k
    rw [show 1 - (-b * q ^ 2) * (q ^ 2) ^ k = 1 + b * q ^ (2 * k + 2) by
      rw [← pow_mul, show 2 * k + 2 = 2 + 2 * k by omega, pow_add]
      ring]
    exact h
  have hprod : aEvenProduct a q ≠ 0 := aEvenProduct_ne_zero a q hq haEven
  have hclearedL : Summable (fun n : ℕ => aClearedLeftTerm a b q n) :=
    summable_aClearedLeftTerm a b q hq hbEven
  have hclearedR : Summable (fun n : ℕ => aClearedRightTerm a b q n) :=
    summable_aClearedRightTerm a b q hq hbEven
  have hleft : Summable (fun n : ℕ =>
      qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2))) := by
    have h := hclearedL.mul_left (aEvenProduct a q)⁻¹
    apply h.congr
    intro n
    rw [← aEvenProduct_mul_leftTerm a b q hq haEven n]
    rw [inv_mul_cancel_left₀ hprod]
    exact (nodeLeft_eq_leftTerm a b q n).symm
  have hrightSummable : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a * q) (q ^ 2) n * qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (2 * n) * q ^ (4 * n ^ 2 + n) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) n)) := by
    have h := hclearedR.mul_left (aEvenProduct a q)⁻¹
    apply h.congr
    intro n
    rw [← aEvenProduct_mul_rightTerm a b q hq haEven n]
    rw [inv_mul_cancel_left₀ hprod]
    exact (nodeRight_eq_rightTerm a b q n).symm
  have hright : HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a * q) (q ^ 2) n * qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (2 * n) * q ^ (4 * n ^ 2 + n) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) n))
      ((∑' n : ℕ,
        qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2)))) := by
    apply (Summable.hasSum_iff hrightSummable).mpr
    have hcleared := entry433_identity a b q hq haEven hbEven
    simp only [leftSeries, rightSeries] at hcleared
    rw [show (∑' n : ℕ, leftTerm a b q n) =
        ∑' n : ℕ, qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2)) from by
          apply tsum_congr
          intro n
          exact (nodeLeft_eq_leftTerm a b q n).symm] at hcleared
    rw [show (∑' n : ℕ, rightTerm a b q n) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * ch04ScaledPoch b (a * q) (q ^ 2) n * qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (2 * n) * q ^ (4 * n ^ 2 + n) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) n) from by
          apply tsum_congr
          intro n
          exact (nodeRight_eq_rightTerm a b q n).symm] at hcleared
    exact hcleared.symm
  exact ⟨hleft, hright⟩
