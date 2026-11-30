-- Prove2me | Theorems.hex_2e.hex_c1.Thm_Dipath_Dihomotopic_quot_reparam
-- name    : Dipath.Dihomotopic.quot_reparam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:30:08.417705+00:00
-- url     : https://prove2.me/theorems/2ec19491-5798-5254-a74a-aa2644c1c669
-- title:
--   Dihomotopic: quot reparam
-- statement:
--   The Dihomotopic construction uses the quot reparam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L703-L706
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean#L703-L706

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

theorem Dipath.Dihomotopic.quot_reparam (γ : Dipath x y) {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    @Eq (Dipath.Dihomotopic.Quotient _ _) ⟦γ.reparam f hf₀ hf₁⟧ ⟦γ⟧ := by sorry
