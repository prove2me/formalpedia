-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T22:19:51.92003+00:00
-- url     : https://prove2.me/submissions/9cab9f6b-a1b5-4899-bb5e-8850dd2c5b57

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_0e.hex_2f.Def_RNotes_P2M_PartI_entry_3_4_1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_4_1`

Title: Cubic value at exp of minus pi sqrt ten.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.4.1, p. 105.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    (ch03CubicConverges ((ch03SignedRoot (Real.exp ((-Real.pi) * (Real.sqrt 10)))) : ℂ)) ∧
    (((1 + (Real.sqrt 5)) * (Real.sqrt ((Real.sqrt 6) + (Real.sqrt 5)))) ≠ 0) ∧
    (ch03CubicReal (Real.exp (-Real.pi * Real.sqrt 10)) = (Real.sqrt (9 + 3 * Real.sqrt 6) - Real.sqrt (7 + 3 * Real.sqrt 6)) / ((1 + Real.sqrt 5) * Real.sqrt (Real.sqrt 6 + Real.sqrt 5))) := by
  constructor
  · set r : ℝ := ch03SignedRoot (Real.exp ((-Real.pi) * (Real.sqrt 10))) with hrdef
    have hroot : r = Real.exp (-(Real.pi * Real.sqrt 10)/3) := by
      rw [hrdef]
      rw [show (-Real.pi) * (Real.sqrt 10) = -(Real.pi * Real.sqrt 10) by ring]
      exact (signed_root_exp (c := Real.pi * Real.sqrt 10) (by positivity)).1
    have hr0 : 0 < r := by rw [hroot]; positivity
    have hr1 : r < 1 := by
      rw [hroot, Real.exp_lt_one_iff]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
      nlinarith
    have hrnorm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact hr1
    exact (entry_3_3_1_a (r : ℂ) hrnorm).1
  constructor
  · positivity
  · set s5 : ℝ := Real.sqrt 5 with hs5
    set s6 : ℝ := Real.sqrt 6 with hs6
    set A : ℝ := Real.sqrt (9 + 3*s6) with hA
    set B : ℝ := Real.sqrt (7 + 3*s6) with hB
    set C : ℝ := Real.sqrt (s6 + s5) with hC
    set T : ℝ := (A - B)/((1+s5)*C) with hT
    set u : ℝ := ch03CubicReal (Real.exp (-Real.pi * Real.sqrt 10)) with hu_def
    have h5 : s5^2 = 5 := by rw [hs5]; exact Real.sq_sqrt (by norm_num)
    have h6 : s6^2 = 6 := by rw [hs6]; exact Real.sq_sqrt (by norm_num)
    have hA2 : A^2 = 9 + 3*s6 := by rw [hA]; exact Real.sq_sqrt (by positivity)
    have hB2 : B^2 = 7 + 3*s6 := by rw [hB]; exact Real.sq_sqrt (by positivity)
    have hC2 : C^2 = s6 + s5 := by rw [hC]; exact Real.sq_sqrt (by positivity)
    have hApos : 0 < A := by rw [hA]; positivity
    have hBpos : 0 < B := by rw [hB]; positivity
    have hCpos : 0 < C := by rw [hC]; positivity
    have hs5pos : 0 < s5 := by rw [hs5]; positivity
    have hs6pos : 0 < s6 := by rw [hs6]; positivity
    have hs5_lt3 : s5 < 3 := by
      rw [hs5]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have hs6_gt_s5 : s5 < s6 := by
      rw [hs5, hs6]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hAB : B < A := by
      have hsq : B^2 < A^2 := by nlinarith [hA2, hB2]
      nlinarith [hsq, hApos, hBpos]
    have hTpos : 0 < T := by
      rw [hT]
      apply div_pos
      · linarith
      · positivity
    have hDlt : (A-B)^2 < 1 := by
      have hsum : 2 < A + B := by nlinarith [hA2, hApos, hBpos]
      have hdiff : A - B = 2/(A+B) := by
        field_simp [ne_of_gt (by linarith : 0 < A+B)]
        nlinarith [hA2, hB2]
      rw [hdiff, div_pow, div_lt_one (by positivity)]
      nlinarith [hsum]
    set kap : ℝ := (5 - 3*s5 + 3*s6 - s5*s6)/4 with hkap
    set b1 : ℝ := (7 - 3*s5 + 3*s6 - s5*s6)/2 with hb1
    set b2 : ℝ := (7 - 3*s5 - 3*s6 + s5*s6)/2 with hb2
    set g2 : ℝ := (-5 + 3*s5 + 3*s6 - s5*s6)/4 with hg2
    have hF3 : (1+s5)^2*(s6+s5)*(s6-s5)*(3-s5) = 8 := by
      linear_combination (s5^3 - s5^2 - s5*s6^2 + s6^2 - 8) * h5 + 8 * h6
    have hT2 : T^2 = kap*(A-B)^2/2 := by
      have hden : (1+s5)^2*(s6+s5) ≠ 0 := by positivity
      rw [hT, div_pow, mul_pow, hC2, div_eq_iff hden]
      rw [hkap]
      linear_combination (-(A-B)^2/8) * hF3 + ((A-B)^2*(1+s5)^2*(s6+s5)/8) * h5
    have hA3 : (2-(A-B)^2)^2 = 4*(7+3*s6)*(A-B)^2 := by
      linear_combination (A^2 - 4*A*B + 6*B^2 - 9*s6 - 23) * hA2 + (-4*A*B + B^2 + 9*s6 + 29) * hB2
    have hA4 : b1^2 = kap*(14+6*s6) := by
      rw [hb1, hkap]
      linear_combination (s6+3)^2/4 * h5 - h6
    have hkap_pos : 0 < kap := by
      rw [hkap]
      have h1 : 0 < (s6-s5)*(3-s5) := mul_pos (by linarith) (by linarith)
      have h2 : (5 - 3*s5 + 3*s6 - s5*s6) = (s6-s5)*(3-s5) := by linear_combination -h5
      rw [h2]
      positivity
    have hb1_pos : 0 < b1 := by
      rw [hb1]
      have h1 : 0 < (s6-s5)*(3-s5) := mul_pos (by linarith) (by linarith)
      have h2 : (7 - 3*s5 + 3*s6 - s5*s6) = (s6-s5)*(3-s5) + 2 := by linear_combination -h5
      rw [h2]
      positivity
    have hA5 : T^2 + b1*T - kap = 0 := by
      have hsq : (((5 - 3*s5 + 3*s6 - s5*s6)/4) - T^2)^2
          = (((7 - 3*s5 + 3*s6 - s5*s6)/2)*T)^2 := by
        linear_combination
          (-(2*((5 - 3*s5 + 3*s6 - s5*s6)/4) - T^2
              - ((5 - 3*s5 + 3*s6 - s5*s6)/4)*(A-B)^2/2)
            - ((5 - 3*s5 + 3*s6 - s5*s6)/4)*(14+6*s6)) * hT2
          + (((5 - 3*s5 + 3*s6 - s5*s6)/4)^2/4) * hA3
          - T^2 * hA4
      have hpos1 : 0 < kap - T^2 := by
        rw [hT2]
        have h1 : 0 < 1 - (A-B)^2/2 := by linarith [hDlt]
        have hprod : 0 < kap * (1 - (A-B)^2/2) := mul_pos hkap_pos h1
        have heq : kap - kap*(A-B)^2/2 = kap * (1 - (A-B)^2/2) := by ring
        rwa [heq]
      have hpos2 : 0 < b1*T := mul_pos hb1_pos hTpos
      have heq : kap - T^2 = b1*T :=
        (pow_left_inj₀ hpos1.le hpos2.le (by norm_num : (2:ℕ) ≠ 0)).mp hsq
      linarith
    have hA6 : (14+6*s5)*T^4 + 8*T^3 + (14+6*s5)*T - 1 = 0 := by
      have hcoef3 : 8 - (14+6*s5)*(b1+b2) = 0 := by
        rw [hb1, hb2]
        linear_combination 18 * h5
      have hcoef2 : (14+6*s5)*(g2-kap+b1*b2) = 0 := by
        rw [hb1, hb2, hg2, hkap]
        linear_combination (3*(14+6*s5)/4) * h5 - ((14+6*s5)*(3-s5)^2/4) * h6
      have hcoef1 : (14+6*s5) - (14+6*s5)*(b1*g2-kap*b2) = 0 := by
        rw [hb1, hb2, hg2, hkap]
        linear_combination (3*(14+6*s5)/4) * h5 - ((14+6*s5)*(3-s5)^2/4) * h6
      have hcoef0 : -1 + (14+6*s5)*kap*g2 = 0 := by
        rw [hg2, hkap]
        linear_combination ((14+6*s5)*(3-s5)^2/16) * h6 - ((78+18*s5)/16) * h5
      have hfac : (14+6*s5)*T^4 + 8*T^3 + (14+6*s5)*T - 1
          = (14+6*s5)*(T^2 + b1*T - kap)*(T^2 + b2*T + g2) := by
        have h1 : (14+6*s5)*(T^2 + b1*T - kap)*(T^2 + b2*T + g2)
            = (14+6*s5)*T^4 + (14+6*s5)*(b1+b2)*T^3
              + (14+6*s5)*(g2-kap+b1*b2)*T^2
              + (14+6*s5)*(b1*g2-kap*b2)*T
              - (14+6*s5)*kap*g2 := by ring
        rw [h1]
        linear_combination (T^3) * hcoef3 - (T^2) * hcoef2 + T * hcoef1 + hcoef0
      rw [hfac, hA5]
      simp
    have hPu : (14+6*s5)*u^4 + 8*u^3 + (14+6*s5)*u - 1 = 0 := by
      have h := e341_V7 u hu_def
      rw [← hs5] at h
      exact h
    have hu_pos : 0 < u := by
      rw [hu_def]
      have ht0 : 0 < Real.exp (-Real.pi * Real.sqrt 10) := Real.exp_pos _
      have ht1 : Real.exp (-Real.pi * Real.sqrt 10) < 1 := by
        rw [Real.exp_lt_one_iff, neg_mul]
        exact neg_lt_zero.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num)))
      exact (cubic_product_real_signs ht0 ht1).1
    have hA7 : u = T := by
      have hdiff : (14+6*s5)*u^4 + 8*u^3 + (14+6*s5)*u - 1
          - ((14+6*s5)*T^4 + 8*T^3 + (14+6*s5)*T - 1)
          = (u - T) * ((14+6*s5)*(u^3+u^2*T+u*T^2+T^3)
              + 8*(u^2+u*T+T^2) + (14+6*s5)) := by ring
      have hpos : 0 < (14+6*s5)*(u^3+u^2*T+u*T^2+T^3)
              + 8*(u^2+u*T+T^2) + (14+6*s5) := by
        positivity
      have hzero : (u - T) * ((14+6*s5)*(u^3+u^2*T+u*T^2+T^3)
              + 8*(u^2+u*T+T^2) + (14+6*s5)) = 0 := by rw [← hdiff, hPu, hA6, sub_zero]
      have : u - T = 0 := (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hpos)
      exact sub_eq_zero.mp this
    exact hA7

