-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_common_angular_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T02:24:26.087235+00:00
-- url     : https://prove2.me/submissions/f4e1a45b-1ffd-477a-88c3-30fcdf188def

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_87.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_covariance
import Theorems.hex_3e.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_product_lower

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

theorem solution {a b M0 M1 L0 L1 ell : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (horder : 0 ≤ (M0-M1)*(L0-L1)) (hell : ell ≤ a*L0+b*L1) :
    0 ≤ a*M0*(L0-ell)+b*M1*(L1-ell) := by
  have hc := two_knot_product_lower ha hb hab horder
  have hM : 0 ≤ a*M0+b*M1 := add_nonneg (mul_nonneg ha hM0) (mul_nonneg hb hM1)
  have hp := mul_nonneg hM (sub_nonneg.mpr hell)
  nlinarith only [hc, hp]
