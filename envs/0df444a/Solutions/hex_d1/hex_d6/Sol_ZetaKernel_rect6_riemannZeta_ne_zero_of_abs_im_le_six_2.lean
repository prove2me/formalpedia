-- Prove2me | solution 2 for ZetaKernel.rect6_riemannZeta_ne_zero_of_abs_im_le_six
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T01:20:47.482159+00:00
-- url     : https://prove2.me/submissions/1b7567ba-f777-4c9b-83e1-2123f070c3b5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_98.hex_28.Thm_ZetaKernel_height_six_remaining_right_strips
import Theorems.hex_05.hex_be.Thm_MasulloRH_quarter_shift_conjugate_test_zero_free_through_twenty_seven_fourths
import Theorems.hex_d7.hex_52.Thm_zeta_ne_zero_of_mem_strip_of_abs_im_le_two

open Complex

theorem solution {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (him : |s.im| ≤ 6) : riemannZeta s ≠ 0 := by
  have rightStrip (w : ℂ) (hhalf : (1 / 2 : ℝ) ≤ w.re)
      (hlt : w.re < 1) (hheight : |w.im| ≤ 6) : riemannZeta w ≠ 0 := by
    by_cases hlo : (9 / 16 : ℝ) ≤ w.re
    · by_cases hhi : w.re ≤ (15 / 16 : ℝ)
      · exact MasulloRH.quarter_shift_conjugate_test_zero_free_through_twenty_seven_fourths
          w hlo hhi (hheight.trans (by norm_num))
      · by_cases hsmall : |w.im| ≤ 2
        · exact zeta_ne_zero_of_mem_strip_of_abs_im_le_two w (by linarith) hlt hsmall
        · exact ZetaKernel.height_six_remaining_right_strips w hhalf hlt
            (lt_of_not_ge hsmall) hheight (Or.inr (lt_of_not_ge hhi))
    · by_cases hsmall : |w.im| ≤ 2
      · exact zeta_ne_zero_of_mem_strip_of_abs_im_le_two w (by linarith) hlt hsmall
      · exact ZetaKernel.height_six_remaining_right_strips w hhalf hlt
          (lt_of_not_ge hsmall) hheight (Or.inl (lt_of_not_ge hlo))
  by_cases hhalf : (1 / 2 : ℝ) ≤ s.re
  · exact rightStrip s hhalf h1 him
  · intro hz
    have hnat (n : ℕ) : s ≠ -n := by
      intro heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs1 : s ≠ 1 := by
      intro heq
      simp [heq] at h1
    have reflectZero : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_one_sub hnat hs1, hz, mul_zero]
    apply rightStrip (1 - s) _ _ _ reflectZero
    · simp only [Complex.sub_re, Complex.one_re]
      linarith
    · simp only [Complex.sub_re, Complex.one_re]
      linarith
    · simpa only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using him
