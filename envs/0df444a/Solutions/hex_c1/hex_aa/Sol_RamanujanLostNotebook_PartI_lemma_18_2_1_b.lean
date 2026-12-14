-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_18_2_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:34:28.212063+00:00
-- url     : https://prove2.me/submissions/69a3ccfd-3e18-4425-921d-5f281f0c3558

import Definitions.hex_65.hex_c9.Def_RNotes_PartI_Chapter18_Entry_18_2_6_d2
import Definitions.hex_50.hex_cf.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticY
import Definitions.hex_b8.hex_48.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticZ
import Definitions.hex_62.hex_bd.Def_RNotes_PartI_Chapter18_Lemma_18_2_1_Moments
import Definitions.hex_5d.hex_e1.Def_RNotes_PartI_Chapter18_Entry_18_2_6
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_18_2_1_b`

Title: Alternating hyperbolic moment of order 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Lemma 18.2.1, p. 399.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open RNotes.PartIII.Basic.QSeries
open RNotes.PartI.Chapter05.ThetaConstants
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ch18EllipticZ x ∧ 0 < ch18EllipticY x ∧
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * x ^ n) ∧
      Summable (fun n : ℕ => ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * (1 - x) ^ n) ∧
      HasSum (fun n : ℕ => (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) ^ 2 / Real.sinh (((2 * n + 1 : ℕ) : ℝ) * ch18EllipticY x / 2))
        (ch18EllipticZ x ^ 3 * (1 - x) * Real.sqrt x / 2) := by
  obtain ⟨hZ0, hY0, hsumm_x, hsumm_1x⟩ := ch18_lemma_prelude x hx0 hx1
  refine ⟨hZ0, hY0, hsumm_x, hsumm_1x, ?_⟩
  have hZth := ch18_nome_thetaThree x hx0 hx1
  have hk := ch18_sqrt_eq_thetaModulus x hx0 hx1
  set Y := ch18EllipticY x with hYdef
  set r : ℝ := Real.exp (-Y / 2) with hrdef
  set q : ℝ := Real.exp (-Y) with hqdef
  have hYpos : 0 < Y := hY0
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrq : r ^ 2 = q := by
    rw [sq, hrdef, hqdef, ← Real.exp_add]
    congr 1
    ring
  have hsqrtq : Real.sqrt q = r := by rw [← hrq, Real.sqrt_sq hr0.le]
  have hq2abs : |q ^ 2| < 1 := by
    rw [abs_of_pos (pow_pos hq0 2)]
    exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  let f : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * ((2 * n + 1 : ℕ) : ℝ) ^ 2 /
      Real.sinh (((2 * n + 1 : ℕ) : ℝ) * Y / 2)
  -- (a) each real summand is twice the complex-product summand at `r`.
  have hterm : ∀ n : ℕ, f n = 2 * ((-1 : ℝ) ^ n * ((2*n+1 : ℕ) : ℝ) ^ 2 * r ^ (2*n+1) /
      (1 - (r^2) ^ (2*n+1))) := by
    intro n
    dsimp only [f]
    set a : ℝ := ((2*n+1 : ℕ) : ℝ) * Y / 2 with ha
    set t : ℝ := Real.exp (-a) with ht
    have ht0 : t ≠ 0 := Real.exp_ne_zero _
    have hrpow : r ^ (2*n+1) = t := by
      rw [ht, ha, hrdef, ← Real.exp_nat_mul]
      congr 1
      ring
    have hr2pow : (r^2) ^ (2*n+1) = t ^ 2 := by
      rw [← pow_mul, mul_comm 2 (2*n+1), pow_mul, hrpow]
    have hsinh : Real.sinh a = (1 - t^2) / (2*t) := by
      rw [Real.sinh_eq, ← ht, show Real.exp a = t⁻¹ by rw [ht, Real.exp_neg, inv_inv]]
      have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0
      rw [eq_div_iff (mul_ne_zero two_ne_zero ht0)]
      linear_combination hinv
    rw [hr2pow, hrpow, hsinh, div_div_eq_mul_div]
    ring
  -- (b) summability, from the exponential bound.
  have hfsum : Summable f := by
    refine (RNotes.PartI.Chapter18.Lemma_18_2_1.ch18_moment_bound_summable hYpos 2).of_norm_bounded ?_
    intro n
    show ‖f n‖ ≤ 2 / (1 - Real.exp (-Y)) * ((2*n+1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4))
    have hc1 : (1:ℝ) ≤ ((2*n+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*n+1)
    have hpos : 0 < ((2*n+1 : ℕ) : ℝ) * Y / 2 := by positivity
    have hs : 0 < Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) := Real.sinh_pos_iff.mpr hpos
    have hb := RNotes.PartI.Chapter18.Lemma_18_2_1.one_div_sinh_le hYpos hc1
    have hden : 0 < 1 - Real.exp (-Y) := by
      have := Real.exp_lt_one_iff.mpr (show -Y < 0 by linarith)
      linarith
    have hexp_le : 2 * Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 2)) ≤
        2 * Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4)) := by
      have hc0 : (0:ℝ) ≤ ((2*n+1 : ℕ) : ℝ) := by positivity
      apply mul_le_mul_of_nonneg_left
      · apply Real.exp_le_exp.mpr
        linarith
      · norm_num
    have hnorm : ‖f n‖ = ((2*n+1 : ℕ) : ℝ) ^ 2 *
        (1 / Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2)) := by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2*n+1 : ℕ) : ℝ) ^ 2)]
      ring
    rw [hnorm]
    calc ((2*n+1 : ℕ) : ℝ) ^ 2 * (1 / Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2))
        ≤ ((2*n+1 : ℕ) : ℝ) ^ 2 * (2 * Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 2)) /
            (1 - Real.exp (-Y))) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ ((2*n+1 : ℕ) : ℝ) ^ 2 * (2 * Real.exp (-(((2*n+1 : ℕ) : ℝ) * Y / 4)) /
            (1 - Real.exp (-Y))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_le hden.le) (by positivity)
      _ = _ := by ring
  -- (c) the theta side: `Z^3 (1-x) sqrt x / 2 * M^4 = 2 r E^6 P^4`.
  obtain ⟨_, h3pos, _⟩ := theta_constants_pos q hq0 hq1
  have h3ne : thetaThree q ≠ 0 := h3pos.ne'
  have hquart := theta_quartic q hq0 hq1
  have hxval : x = thetaTwo q ^ 4 / thetaThree q ^ 4 := by
    calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0.le).symm
      _ = _ := by rw [hk, thetaModulus]; ring
  have hT : ch18EllipticZ x ^ 3 * (1 - x) * Real.sqrt x / 2
      = thetaFour q ^ 4 * thetaTwo q ^ 2 / 2 := by
    rw [hZth, hk, thetaModulus, hxval]
    have h1x : 1 - thetaTwo q ^ 4 / thetaThree q ^ 4 = thetaFour q ^ 4 / thetaThree q ^ 4 := by
      rw [eq_div_iff (pow_ne_zero 4 h3ne), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 4 h3ne)]
      linarith
    rw [h1x]
    field_simp
  have hθ2sq : thetaTwo q ^ 2 =
      4 * r * realQPoch (q^2) (q^2) ^ 2 * realQPoch (-(q^2)) (q^2) ^ 4 := by
    rw [thetaTwo_product q hq0 hq1]
    have hqpow : (q ^ ((1 : ℝ) / 4)) ^ 2 = r := by
      rw [← hsqrtq, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    calc _ = 4 * (q ^ ((1 : ℝ) / 4)) ^ 2 * realQPoch (q^2) (q^2) ^ 2 *
          realQPoch (-(q^2)) (q^2) ^ 4 := by ring
      _ = _ := by rw [hqpow]
  have hunitR : realQPoch q (q^2) * realQPoch (-q) (q^2) * realQPoch (-(q^2)) (q^2) = 1 := by
    apply Complex.ofReal_injective
    have h := ch18_unit_product q hq0 hq1
    push_cast
    rw [ofReal_realQPoch q (q^2) hq2abs, ofReal_realQPoch (-q) (q^2) hq2abs,
      ofReal_realQPoch (-(q^2)) (q^2) hq2abs]
    exact_mod_cast h
  have hTM : (ch18EllipticZ x ^ 3 * (1 - x) * Real.sqrt x / 2) * realQPoch (-q) (q^2) ^ 4
      = 2 * r * realQPoch (q^2) (q^2) ^ 6 * realQPoch q (q^2) ^ 4 := by
    rw [hT, thetaFour_product q hq0 hq1, hθ2sq]
    linear_combination (2 * r * realQPoch (q^2) (q^2) ^ 6 * realQPoch q (q^2) ^ 4 *
      ((realQPoch q (q^2) * realQPoch (-q) (q^2) * realQPoch (-(q^2)) (q^2)) ^ 3 +
       (realQPoch q (q^2) * realQPoch (-q) (q^2) * realQPoch (-(q^2)) (q^2)) ^ 2 +
       realQPoch q (q^2) * realQPoch (-q) (q^2) * realQPoch (-(q^2)) (q^2) + 1)) * hunitR
  have hMne : realQPoch (-q) (q^2) ≠ 0 := by
    intro h
    rw [h] at hunitR
    simp at hunitR
  -- (d) the complex product side.
  have hrC : (r:ℂ) ^ 2 = ((q:ℝ):ℂ) := by rw [← hrq, Complex.ofReal_pow]
  have hQC : ((r:ℂ) ^ 2) ^ 2 = ((q^2 : ℝ) : ℂ) := by rw [hrC, Complex.ofReal_pow]
  have hEC : qPochhammerInf (((r:ℂ)^2)^2) (((r:ℂ)^2)^2) = ((realQPoch (q^2) (q^2) : ℝ) : ℂ) := by
    rw [hQC]
    exact (ofReal_realQPoch (q^2) (q^2) hq2abs).symm
  have hPC : qPochhammerInf ((r:ℂ)^2) (((r:ℂ)^2)^2) = ((realQPoch q (q^2) : ℝ) : ℂ) := by
    rw [hQC, hrC]
    exact (ofReal_realQPoch q (q^2) hq2abs).symm
  have hMC : qPochhammerInf (-((r:ℂ)^2)) (((r:ℂ)^2)^2) = ((realQPoch (-q) (q^2) : ℝ) : ℂ) := by
    rw [hQC, hrC, ← Complex.ofReal_neg]
    exact (ofReal_realQPoch (-q) (q^2) hq2abs).symm
  have hrnorm : ‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hprod := RNotes.PartI.Chapter18.Entry_18_2_6.ch18_altOddMoment_product (r:ℂ) hrnorm
    (Complex.ofReal_ne_zero.mpr hr0.ne')
  rw [hEC, hPC, hMC] at hprod
  have hfg : ∀ n, ((f n : ℝ) : ℂ) = 2 * ((-1:ℂ)^n*((2*n+1 : ℕ) : ℂ)^2*(r:ℂ)^(2*n+1)/
      (1-((r:ℂ)^2)^(2*n+1))) := by
    intro n
    rw [hterm n]
    push_cast
    ring
  have hTMC : ((ch18EllipticZ x ^ 3 * (1 - x) * Real.sqrt x / 2 : ℝ) : ℂ) *
      ((realQPoch (-q) (q^2) : ℝ) : ℂ) ^ 4 = 2 * (r:ℂ) * ((realQPoch (q^2) (q^2) : ℝ) : ℂ) ^ 6 *
      ((realQPoch q (q^2) : ℝ) : ℂ) ^ 4 := by exact_mod_cast hTM
  have hval : ∑' n, f n = ch18EllipticZ x ^ 3 * (1 - x) * Real.sqrt x / 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, tsum_congr hfg, tsum_mul_left]
    apply mul_right_cancel₀ (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hMne))
    linear_combination 2 * hprod - hTMC
  have hfs := hfsum.hasSum
  rw [hval] at hfs
  exact hfs
