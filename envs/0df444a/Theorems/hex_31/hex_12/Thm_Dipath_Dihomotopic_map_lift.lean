-- Prove2me | Theorems.hex_31.hex_12.Thm_Dipath_Dihomotopic_map_lift
-- name    : Dipath.Dihomotopic.map_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:29:49.626051+00:00
-- url     : https://prove2.me/theorems/3112ee28-f8a9-5a2b-b495-5f54ba8c6ed5
-- title:
--   Dihomotopic: map lift
-- statement:
--   The Dihomotopic construction uses the map lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L700-L701
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L700-L701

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
open Dipath.Dihomotopic
attribute [local instance] Dihomotopic.setoid

theorem Dipath.Dihomotopic.map_lift (P₀ : Dipath x y) (f : D(X, Y)) :
  ⟦P₀.map f⟧ = Quotient.mapFn ⟦P₀⟧ f := by sorry
