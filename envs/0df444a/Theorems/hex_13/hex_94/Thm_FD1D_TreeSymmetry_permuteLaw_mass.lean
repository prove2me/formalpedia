-- Prove2me | Theorems.hex_13.hex_94.Thm_FD1D_TreeSymmetry_permuteLaw_mass
-- name    : FD1D.TreeSymmetry.permuteLaw_mass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:12:40.512438+00:00
-- url     : https://prove2.me/theorems/1394821b-b32e-48db-b673-8a26afa3f22a
-- title:
--   Tree Symmetry: permute Law mass
-- statement:
--   The Tree Symmetry construction uses the permute Law mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1108-L1112
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1108-L1112

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.permuteLaw_mass
    {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (μ : FiniteLaw α) (x : α) :
    (permuteLaw e μ).mass x = μ.mass (e.symm x) := by sorry

attribute [defeq] FD1D.TreeSymmetry.permuteLaw_mass
