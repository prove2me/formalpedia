-- Prove2me | Theorems.hex_48.hex_33.Thm_Auto_aux_reduction_orientation_zero_alpha0_integral_bound
-- name    : Auto.aux_reduction_orientation_zero_alpha0_integral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:08.720757+00:00
-- url     : https://prove2.me/theorems/4833dc54-48a8-4f1f-b079-ccd412b4f0c4
-- title:
--   Auto: aux reduction orientation zero alpha0 integral bound
-- statement:
--   The stationary positive-height orientation-zero post-loss contribution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1871-L1971
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1871-L1971

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_orientation_zero_alpha0_integral_bound (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam w0 *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (Real.sqrt 2 * w1) := by sorry
