-- Prove2me | Theorems.hex_0c.hex_6b.Thm_Auto_aux_reduction_orientation_one_alpha_one
-- name    : Auto.aux_reduction_orientation_one_alpha_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:27.593495+00:00
-- url     : https://prove2.me/theorems/0c6b3192-5a1e-5e39-89dc-3246fea08c96
-- title:
--   Auto: aux reduction orientation one alpha one
-- statement:
--   The translated (`α = 1`) post-loss occurrence in the positive-height
--   rotated case is controlled in exact `W 1` coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1398-L1517
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1398-L1517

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

theorem Auto.aux_reduction_orientation_one_alpha_one (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₀lam : t₀ ≤ lam) :
    (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) ≤
      2 ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁) := by sorry
