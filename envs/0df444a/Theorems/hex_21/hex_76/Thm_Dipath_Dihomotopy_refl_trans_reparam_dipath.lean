-- Prove2me | Theorems.hex_21.hex_76.Thm_Dipath_Dihomotopy_refl_trans_reparam_dipath
-- name    : Dipath.Dihomotopy.refl_trans_reparam_dipath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:26:15.279281+00:00
-- url     : https://prove2.me/theorems/2176858e-ec2b-52c0-83e3-1fdf77a2ce06
-- title:
--   Dihomotopy: refl trans reparam dipath
-- statement:
--   The Dihomotopy construction uses the refl trans reparam dipath property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/trans_refl.lean#L125-L131
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/trans_refl.lean#L125-L131

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext

set_option autoImplicit true
open DirectedSpace DirectedMap
open scoped unitInterval
universe u v
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x₀ x₁ : X}
noncomputable section
open Dipath
open Dipath.Dihomotopy
open Path.Homotopy

theorem Dipath.Dihomotopy.refl_trans_reparam_dipath (p : Dipath x₀ x₁) : (Dipath.refl x₀).trans p =
    p.reparam ReflTransReparamAuxMap
      (Subtype.ext reflTransReparamAux_zero) (Subtype.ext reflTransReparamAux_one) := by sorry
