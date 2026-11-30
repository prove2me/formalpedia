-- Prove2me | Theorems.hex_13.hex_b8.Thm_FD1D_TreeSymmetry_permuteLaw_stationary
-- name    : FD1D.TreeSymmetry.permuteLaw_stationary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:41.850045+00:00
-- url     : https://prove2.me/theorems/13b8cb1d-f649-55f4-9ab5-14e368c64b7a
-- title:
--   Tree Symmetry: permute Law stationary
-- statement:
--   The Tree Symmetry construction uses the permute Law stationary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1114-L1127
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1114-L1127

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.permuteLaw_stationary
    {α : Type*} [Fintype α] [DecidableEq α]
    {K : FiniteKernel α} {μ : FiniteLaw α} {e : Equiv.Perm α}
    (hK : K.Equivariant e) (hμ : K.IsStationary μ) :
    K.IsStationary (permuteLaw e μ) := by sorry
