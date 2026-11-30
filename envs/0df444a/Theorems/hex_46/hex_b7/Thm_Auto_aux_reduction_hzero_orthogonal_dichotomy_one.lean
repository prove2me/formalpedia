-- Prove2me | Theorems.hex_46.hex_b7.Thm_Auto_aux_reduction_hzero_orthogonal_dichotomy_one
-- name    : Auto.aux_reduction_hzero_orthogonal_dichotomy_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:52.356756+00:00
-- url     : https://prove2.me/theorems/46b7a179-034d-5481-8570-5ca170f262a3
-- title:
--   Auto: aux reduction hzero orthogonal dichotomy one
-- statement:
--   The coordinate dichotomy used to split the second mixed height-zero term.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3347-L3376
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3347-L3376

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

theorem Auto.aux_reduction_hzero_orthogonal_dichotomy_one (w0 w1 : ℝ) :
    |w0 - w1| ≤ (2 * Real.sqrt 2) * |Real.sqrt 2 * w1| ∨
      |Real.sqrt 2 * w0| ≤ (2 * Real.sqrt 2) * |w0 + w1| := by sorry
