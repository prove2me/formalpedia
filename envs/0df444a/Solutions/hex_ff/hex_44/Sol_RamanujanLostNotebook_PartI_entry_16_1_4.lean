-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_16_1_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:09:08.159637+00:00
-- url     : https://prove2.me/submissions/e2d31141-132d-47e8-bd66-b51f2b490151

import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_e8.hex_bf.Def_RNotes_PartI_Chapter16_Entry_16_1_4
import Definitions.hex_0b.hex_4e.Def_RNotes_PartI_Chapter16_Entry_16_1_4_Proof
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_16_1_4`

Title: Gaussian integral of two opposite growing products.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.4, p. 368, eq. (16.1.6).
Follows from: `RNotes.PartI.Chapter16.Entry_16_1_4_Proof.entry_16_1_4 (a b m k) (_hsource : ‖a‖ < 1 ∧ ‖b‖ < 1) (hdom : AnalyticDomain a b m k) : literalStatement a b m k`, statement def `RNotes.PartI.Chapter16.Entry_16_1_4.literalStatement` (display (16.1.6)). The stub imports only the statement module `RNotes.PartI.Chapter16.Entry_16_1_4`; the proof is in `RNotes.PartI.Chapter16.Entry_16_1_4_Proof`, which must be imported.
Difference: `AnalyticDomain a b m k` is `k ≠ 0 ∧ ‖a * exp (-k ^ 2 + 2 * m * k)‖ < 1 ∧ ‖b * exp (-k ^ 2 - 2 * m * k)‖ < 1`, which is the node's `hk`, `hgeom_a`, `hgeom_b` (norm of the exponential of a real number).
Difference: the node adds `Integrable f` and nonvanishing of the two denominator products; the rnote statement has neither.
Difference: rnote writes the nome as `Complex.exp (-2 * (k : ℂ) ^ 2)` and other exponentials as `Complex.exp` of complex arguments; the node uses casts of `Real.exp` (equal by `Complex.ofReal_exp` and `push_cast`).
Difference: rnote `qPochhammerInfinity` is the platform `qPochInf` (same product, name only).
-/
open MeasureTheory
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℂ) (m k : ℝ) (hk : k ≠ 0)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hgeom_a : ‖a‖ * Real.exp (-(k ^ 2) + 2 * m * k) < 1)
    (hgeom_b : ‖b‖ * Real.exp (-(k ^ 2) - 2 * m * k) < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) * qPochInf (-a * (Real.exp (-2 * k ^ 2 + 2 * k * x) : ℂ)) q * qPochInf (-b * (Real.exp (-2 * k ^ 2 - 2 * k * x) : ℂ)) q
    Integrable f ∧ (qPochInf (a * (Real.exp (-(k ^ 2) + 2 * m * k) : ℂ)) q *
        qPochInf (b * (Real.exp (-(k ^ 2) - 2 * m * k) : ℂ)) q) ≠ 0 ∧
      (∫ x : ℝ, f x) =
        (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) * qPochInf (a * b * q) q / (qPochInf (a * (Real.exp (-(k ^ 2) + 2 * m * k) : ℂ)) q * qPochInf (b * (Real.exp (-(k ^ 2) - 2 * m * k) : ℂ)) q) := by
  let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
  let A : ℂ := a * (Real.exp (-(k ^ 2) + 2 * m * k) : ℂ)
  let B : ℂ := b * (Real.exp (-(k ^ 2) - 2 * m * k) : ℂ)
  let f : ℝ → ℂ := fun x =>
    (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
      qPochInf (-a * (Real.exp (-2 * k ^ 2 + 2 * k * x) : ℂ)) q *
      qPochInf (-b * (Real.exp (-2 * k ^ 2 - 2 * k * x) : ℂ)) q
  change Integrable f ∧ (qPochInf A q * qPochInf B q) ≠ 0 ∧
    (∫ x : ℝ, f x) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) *
        qPochInf (a * b * q) q / (qPochInf A q * qPochInf B q)
  have hP (z r : ℂ) : qPochInf z r = RNotes.qPochhammerInfinity z r := rfl
  have hq : ‖q‖ < 1 := by
    change ‖(Real.exp (-2 * k ^ 2) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_lt_one_iff.mpr
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    linarith
  have hA : ‖A‖ < 1 := by
    change ‖a * (Real.exp (-(k ^ 2) + 2 * m * k) : ℂ)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hgeom_a
  have hB : ‖B‖ < 1 := by
    change ‖b * (Real.exp (-(k ^ 2) - 2 * m * k) : ℂ)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hgeom_b
  have habq : ‖a * b * q‖ < 1 := by
    rw [norm_mul, norm_mul]
    calc
      ‖a‖ * ‖b‖ * ‖q‖ ≤ ‖a‖ * ‖b‖ :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg a) (norm_nonneg b)) hq.le
      _ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg a) hb.le
      _ < 1 := ha
  have hprod (z : ℂ) (hz : ‖z‖ < 1) : qPochInf z q ≠ 0 := by
    rw [hP]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one z q hz hq
  have hden : qPochInf A q * qPochInf B q ≠ 0 :=
    mul_ne_zero (hprod A hA) (hprod B hB)
  have hdom : RNotes.PartI.Chapter16.Entry_16_1_4_Proof.AnalyticDomain a b m k := by
    refine ⟨hk, ?_, ?_⟩
    · simpa only [A, RNotes.PartI.Chapter16.Entry_16_1_4_Proof.shiftedA,
        Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] using hA
    · simpa only [B, RNotes.PartI.Chapter16.Entry_16_1_4_Proof.shiftedB,
        Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] using hB
  have hs := RNotes.PartI.Chapter16.Entry_16_1_4_Proof.entry_16_1_4
    a b m k ⟨ha, hb⟩ hdom
  unfold RNotes.PartI.Chapter16.Entry_16_1_4.literalStatement at hs
  have heq : (∫ x : ℝ, f x) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) *
        qPochInf (a * b * q) q / (qPochInf A q * qPochInf B q) := by
    simpa only [f, q, A, B, hP, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat] using hs ⟨ha, hb⟩
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hexp : (Real.exp (m ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hi : (∫ x : ℝ, f x) ≠ 0 := by
    rw [heq]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero hsqrt hexp) (hprod (a * b * q) habq)) hden
  exact ⟨Integrable.of_integral_ne_zero hi, hden, heq⟩
