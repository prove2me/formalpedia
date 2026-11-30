-- Prove2me | Theorems.hex_3e.hex_0f.Thm_Dipath_range_reparam
-- name    : Dipath.range_reparam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:05.628784+00:00
-- url     : https://prove2.me/theorems/3e0f0ad4-a76e-571a-9e43-8202896522ce
-- title:
--   Dipath: range reparam
-- statement:
--   The Dipath construction uses the range reparam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L279-L281
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath.lean#L279-L281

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

theorem Dipath.range_reparam (γ : Dipath x y) (f : D(I, I)) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
  range (γ.reparam f hf₀ hf₁) = range γ := by sorry
