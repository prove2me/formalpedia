-- Prove2me | solution 1 for GlobalTheory.TranslateSpan.diff_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:47.884937+00:00
-- url     : https://prove2.me/submissions/1db2c153-174e-44f2-bfa4-6d63693b2865

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
import Theorems.hex_1d.hex_80.Thm_GlobalTheory_TranslateSpan_coeff_diff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan
namespace GlobalTheory.TranslateSpan
theorem _root_.solution (a b r : ℂ) (p : ℂ[X]) (hab : a ≠ b) (hp : p ≠ 0) : diff a b r p ≠ 0 := by
  intro h
  have h2 := coeff_diff a b r p
  rw [h, coeff_zero] at h2
  exact mul_ne_zero (sub_ne_zero.2 hab) (leadingCoeff_ne_zero.2 hp) h2.symm
end GlobalTheory.TranslateSpan
