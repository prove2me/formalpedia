-- Prove2me | Theorems.hex_38.hex_b3.Thm_SplitDihomotopy_spv_apply
-- name    : SplitDihomotopy.spv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:30:09.501658+00:00
-- url     : https://prove2.me/theorems/38b3b9a9-b998-500a-8080-85c3f8b57954
-- title:
--   Split Dihomotopy: spv apply
-- statement:
--   The Split Dihomotopy construction uses the spv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L97-L100
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L97-L100

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I

set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}

theorem SplitDihomotopy.spv_apply {x y : X} {γ₁ γ₂ : Dipath x y} (F : Dipath.Dihomotopy γ₁ γ₂) (T s t : I) :
    SecondPartVerticallyDihomotopy F T (s, t) = F (⟨_, interp_left_mem_I T s⟩, t) := by sorry
