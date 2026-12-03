-- Prove2me | solution 1 for CoherenceUncertainty.Qubit.lemma_1_eq_17
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:50:45.112179+00:00
-- url     : https://prove2.me/submissions/75a8a99f-4c61-47c6-82db-cf32c3edadfe

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix

set_option autoImplicit false

theorem solution (d : ℕ) (x z r : EuclideanSpace ℂ (Fin d))
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1) :
    ‖inner ℂ r x‖ ^ 2 + ‖inner ℂ r z‖ ^ 2 ≤ 1 + Real.sqrt (‖inner ℂ x z‖ ^ 2) ∧
      |‖inner ℂ r x‖ ^ 2 - ‖inner ℂ r z‖ ^ 2| ≤ Real.sqrt (1 - ‖inner ℂ x z‖ ^ 2) := by
  let a : ℂ := inner ℂ r x
  let b : ℂ := inner ℂ r z
  let c : ℂ := inner ℂ x z
  have hxr : inner ℂ x r = conj a := (inner_conj_symm x r).symm
  have hzr : inner ℂ z r = conj b := (inner_conj_symm z r).symm
  have hzx : inner ℂ z x = conj c := (inner_conj_symm z x).symm
  have hrr : inner ℂ r r = 1 := by simp [hr]
  have hxx : inner ℂ x x = 1 := by simp [hx]
  have hzz : inner ℂ z z = 1 := by simp [hz]
  have hdet : 0 ≤ (Matrix.gram ℂ ![r, x, z]).det.re :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_gram ℂ ![r, x, z]).det_nonneg).1
  rw [Matrix.det_fin_three] at hdet
  change 0 ≤ (inner ℂ r r * inner ℂ x x * inner ℂ z z
      - inner ℂ r r * c * inner ℂ z x
      - a * inner ℂ x r * inner ℂ z z
      + a * c * inner ℂ z r
      + b * inner ℂ x r * inner ℂ z x
      - b * inner ℂ x x * inner ℂ z r).re at hdet
  rw [hrr, hxx, hzz, hxr, hzr, hzx] at hdet
  have hgram : 0 ≤ 1 - ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2
      + 2 * (a * c * conj b).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im] at hdet
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    nlinarith only [hdet]
  have hreal : (a * c * conj b).re ≤ ‖a‖ * ‖c‖ * ‖b‖ := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (a * c * conj b))).2
    simpa only [norm_mul, Complex.norm_conj] using h
  have ha1 : ‖a‖ ≤ 1 := by simpa [a, hr, hx] using norm_inner_le_norm r x
  have hb1 : ‖b‖ ≤ 1 := by simpa [b, hr, hz] using norm_inner_le_norm r z
  have hc1 : ‖c‖ ≤ 1 := by simpa [c, hx, hz] using norm_inner_le_norm x z
  have hcsq : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hab : 2 * ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hbound : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1 - ‖c‖ ^ 2 + 2 * ‖a‖ * ‖b‖ * ‖c‖ := by
    nlinarith only [hgram, hreal]
  constructor
  · rw [Real.sqrt_sq (norm_nonneg _)]
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1 + ‖c‖
    by_cases hc : ‖c‖ < 1
    · have hscaled := mul_le_mul_of_nonneg_left hab (norm_nonneg c)
      have hm : (1 - ‖c‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ (1 - ‖c‖) * (1 + ‖c‖) := by
        nlinarith only [hbound, hscaled]
      exact le_of_mul_le_mul_left hm (sub_pos.mpr hc)
    · have hceq : ‖c‖ = 1 := le_antisymm hc1 (le_of_not_gt hc)
      rw [hceq]
      nlinarith [norm_nonneg a, norm_nonneg b]
  · apply Real.abs_le_sqrt
    change (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 ≤ 1 - ‖c‖ ^ 2
    have hsum0 : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by positivity
    have hsquare := mul_self_le_mul_self hsum0 hbound
    have hrest := mul_nonneg hcsq (sq_nonneg (2 * ‖a‖ * ‖b‖ - ‖c‖))
    nlinarith only [hsquare, hrest]
