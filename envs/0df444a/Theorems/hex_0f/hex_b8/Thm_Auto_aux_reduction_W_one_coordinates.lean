-- Prove2me | Theorems.hex_0f.hex_b8.Thm_Auto_aux_reduction_W_one_coordinates
-- name    : Auto.aux_reduction_W_one_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:39.214132+00:00
-- url     : https://prove2.me/theorems/0fb81272-7c0c-424e-93dc-4b93d375a63e
-- title:
--   Auto: aux reduction W one coordinates
-- statement:
--   The rotated orientation in the coordinates used for the bracket
--   domination proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L795-L806
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L795-L806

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

theorem Auto.aux_reduction_W_one_coordinates (w₀ w₁ : ℝ) :
    W 1 (w₀ - w₁, w₀ + w₁) = (Real.sqrt 2 * w₀, Real.sqrt 2 * w₁) := by sorry
