-- Prove2me | Theorems.hex_12.hex_32.Thm_Dipath_Dihomotopy_range_right_subset
-- name    : Dipath.Dihomotopy.range_right_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:57.230767+00:00
-- url     : https://prove2.me/theorems/1232309a-298c-55f9-81bb-d3a5b76f8dd4
-- title:
--   Dihomotopy: range right subset
-- statement:
--   The Dihomotopy construction uses the range right subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L383-L384
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L383-L384

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open Dipath
open Dipath.Dihomotopy
variable {X : dTopCat} {X₀ X₁ : Set X} {x y : X} {γ₁ γ₂ : Dipath x y}

theorem Dipath.Dihomotopy.range_right_subset (F : Dihomotopy γ₁ γ₂) : range γ₂ ⊆ range F := by sorry
