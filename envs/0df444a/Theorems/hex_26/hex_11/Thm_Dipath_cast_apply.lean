-- Prove2me | Theorems.hex_26.hex_11.Thm_Dipath_cast_apply
-- name    : Dipath.cast_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:04.312522+00:00
-- url     : https://prove2.me/theorems/2611724c-ab44-5c54-b155-f302da67e378
-- title:
--   Dipath: cast apply
-- statement:
--   The Dipath construction uses the cast apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L222-L223
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L222-L223

import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Mathlib.Topology.Homotopy.Path
import Definitions.hex_4d.hex_06.Def_Lean4_dipath
set_option autoImplicit true
noncomputable section
open DirectedMap Set
open scoped unitInterval
universe u
variable {X : Type u} [DirectedSpace X] {x y z : X}
open Dipath
variable (γ : Dipath x y)

theorem Dipath.cast_apply (γ : Dipath x y) {x' y'} (hx : x' = x) (hy : y' = y) (t : I):
  (γ.cast hx hy) t = γ t := by sorry
