-- Prove2me | Theorems.hex_3a.hex_94.Thm_FundamentalCategory_id_eq_path_refl
-- name    : FundamentalCategory.id_eq_path_refl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:16.830027+00:00
-- url     : https://prove2.me/theorems/3a94c0ca-6324-5a50-8f6a-9d8a819d83ef
-- title:
--   Fundamental Category: id eq path refl
-- statement:
--   The Fundamental Category construction uses the id eq path refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fundamental_category.lean#L160-L161
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fundamental_category.lean#L160-L161

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Cat
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
set_option autoImplicit true
open DirectedMap
open CategoryTheory
universe u v
variable {X : Type u} {Y : Type v} [DirectedSpace X] [DirectedSpace Y] {x₀ x₁ : X}
open scoped unitInterval
noncomputable section
open FundamentalCategory
attribute [local instance] Dipath.Dihomotopic.setoid

theorem FundamentalCategory.id_eq_path_refl (x : FundamentalCategory X) :
    𝟙 x = ⟦Dipath.refl x.as⟧ := by sorry
