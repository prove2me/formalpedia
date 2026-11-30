-- Prove2me | Theorems.hex_42.hex_44.Thm_Auto_aux_abs_mToK_le_mToK_abs
-- name    : Auto.aux_abs_mToK_le_mToK_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:19.390016+00:00
-- url     : https://prove2.me/theorems/4244681d-ceb8-5fa5-a694-192cf022eb9b
-- title:
--   Auto: aux abs m To K le m To K abs
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It bounds the absolute value of an M-to-K fibre
--   integral by the M-to-K image of the absolute kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2611-L2617
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2611-L2617

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_abs_mToK_le_mToK_abs (k : ℕ) (hk : 1 ≤ k) (M : MKernel k)
    (z : RealVector k × ℝ) :
    |mToK k hk M z| ≤ mToK k hk (fun y => |M y|) z := by sorry
