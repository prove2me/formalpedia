-- Prove2me | Theorems.hex_21.hex_06.Thm_SplitDihomotopy_fpv_apply
-- name    : SplitDihomotopy.fpv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:30:09.334214+00:00
-- url     : https://prove2.me/theorems/21067e09-597e-5c61-b628-817d59159876
-- title:
--   Split Dihomotopy: fpv apply
-- statement:
--   The Split Dihomotopy construction uses the fpv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L78-L82
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean#L78-L82

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
set_option autoImplicit true
open DirectedMap
open scoped unitInterval
open SplitDihomotopy
variable {X : dTopCat}

theorem SplitDihomotopy.fpv_apply {x y : X} {γ₁ γ₂ : Dipath x y} (F : Dipath.Dihomotopy γ₁ γ₂) (T s t : I) :
    FirstPartVerticallyDihomotopy F T (s, t) = F (T * s, t) := by sorry
