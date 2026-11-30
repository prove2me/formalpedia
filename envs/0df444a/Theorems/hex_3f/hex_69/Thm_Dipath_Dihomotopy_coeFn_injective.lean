-- Prove2me | Theorems.hex_3f.hex_69.Thm_Dipath_Dihomotopy_coeFn_injective
-- name    : Dipath.Dihomotopy.coeFn_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:29:52.688974+00:00
-- url     : https://prove2.me/theorems/3f69fb02-f811-5625-ad73-6d44f1fdf4ec
-- title:
--   Dihomotopy: coe Fn injective
-- statement:
--   The Dihomotopy construction uses the coe Fn injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L42-L43
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L42-L43

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
set_option autoImplicit true
universe u v
open unitIAux
open DirectedUnitInterval
open scoped unitInterval
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x y z : X}
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {p₀ p₁ : Dipath x y}

theorem Dipath.Dihomotopy.coeFn_injective : @Function.Injective (Dihomotopy p₀ p₁) (I × I → X) (⇑) := by sorry
