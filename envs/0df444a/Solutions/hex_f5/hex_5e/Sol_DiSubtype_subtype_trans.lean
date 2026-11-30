-- Prove2me | solution 1 for DiSubtype.subtype_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:35:00.311796+00:00
-- url     : https://prove2.me/submissions/923a3226-40ab-4dda-8823-ab8405b0bf95

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Theorems.hex_67.hex_e2.Thm_Dipath_Dihomotopy_trans_apply
import Theorems.hex_5a.hex_c2.Thm_DirectedMap_DihomotopyRel_trans_apply
import Theorems.hex_b9.hex_f2.Thm_DirectedMap_DihomotopyWith_trans_apply
import Theorems.hex_dd.hex_dc.Thm_DirectedMap_Dihomotopy_trans_apply
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
open DiSubtype
variable {X : dTopCat} {X₀ : Set X}
variable {x y z : X}
namespace DiSubtype
theorem _root_.solution {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ : range (γ₁.trans γ₂) ⊆ X₀) :
    (SubtypeDipath γ₁ (subsets_of_trans_subset hγ).1).trans (SubtypeDipath γ₂ (subsets_of_trans_subset hγ).2) =
    SubtypeDipath (γ₁.trans γ₂) hγ := by
  ext t
  show _ = (γ₁.trans γ₂) t
  rw [Dipath.trans_apply, Dipath.trans_apply,]
  split_ifs <;> rfl
end DiSubtype
