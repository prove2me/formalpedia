-- Prove2me | solution 1 for SymBoolFunc.norm_mul_sub_circProj_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:54.148858+00:00
-- url     : https://prove2.me/submissions/e1eafacf-478c-446f-a905-fe1b8a9c5534

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem norm_circProj {a : ℂ} (ha : a ≠ 0) : ‖circProj a‖ = 1 := by
  simp [circProj, ha]

/-- On `𝕋`, replacing `1 - z/λ` by `1 - z/λ̂` multiplies the modulus by at most
`max(1, |λ|) ≤ e^{|ρ|}`. -/
theorem norm_mul_sub_circProj_le__sol {a z : ℂ} (ha : a ≠ 0) (hz : ‖z‖ = 1) :
    ‖a‖ * ‖z - circProj a‖ ≤ Real.exp (rootDrift a) * ‖z - a‖ := by
  set r := ‖a‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr ha
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  set u := circProj a with hu
  have hu1 : ‖u‖ = 1 := norm_circProj ha
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; norm_num at hu1
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  have hau : a = (r : ℂ) * u := by rw [hu, circProj, hr]; field_simp
  set w := z / u with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_div, hz, hu1, div_one]
  have e1 : ‖z - u‖ = ‖w - 1‖ := by
    rw [show z - u = (w - 1) * u by rw [hw]; field_simp, norm_mul, hu1, mul_one]
  have e2 : ‖z - a‖ = ‖w - r‖ := by
    rw [hau, show z - (r : ℂ) * u = (w - r) * u by rw [hw]; field_simp, norm_mul, hu1, mul_one]
  rw [e1, e2]
  have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans hw1.le
  have hnorm : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rw [hw1, Complex.normSq_apply] at this; linarith
  have hsq1 : ‖w - 1‖ ^ 2 = 2 - 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]; nlinarith
  have hsq2 : ‖w - r‖ ^ 2 = 1 - 2 * r * w.re + r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]; nlinarith
  have hK : max 1 r ≤ Real.exp (rootDrift a) := by
    rw [rootDrift]
    apply max_le
    · exact Real.one_le_exp (abs_nonneg _)
    · calc r = Real.exp (Real.log r) := (Real.exp_log hr0).symm
        _ ≤ Real.exp |Real.log r| := Real.exp_le_exp.mpr (le_abs_self _)
  have key : r * ‖w - 1‖ ≤ max 1 r * ‖w - r‖ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow,
      hsq1, hsq2]
    rcases le_total 1 r with h1 | h1
    · rw [max_eq_right h1]
      have : 0 ≤ r ^ 2 * ((r - 1) * (r + 1 - 2 * w.re)) :=
        mul_nonneg (sq_nonneg r) (mul_nonneg (by linarith) (by linarith))
      nlinarith
    · rw [max_eq_left h1]
      have h2 : 0 ≤ 1 + r - 2 * w.re * r := by nlinarith
      have : 0 ≤ (1 - r) * (1 + r - 2 * w.re * r) := mul_nonneg (by linarith) h2
      nlinarith
  calc r * ‖w - 1‖ ≤ max 1 r * ‖w - r‖ := key
    _ ≤ Real.exp (rootDrift a) * ‖w - r‖ := by gcongr

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_mul_sub_circProj_le__sol := @SymBoolFunc.norm_mul_sub_circProj_le__sol
