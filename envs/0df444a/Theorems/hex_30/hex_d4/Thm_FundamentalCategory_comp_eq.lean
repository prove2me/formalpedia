-- Prove2me | Theorems.hex_30.hex_d4.Thm_FundamentalCategory_comp_eq
-- name    : FundamentalCategory.comp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:31:22.373459+00:00
-- url     : https://prove2.me/theorems/30d45213-3c1c-5dd0-b5a2-4b4fb6d04d4b
-- title:
--   Fundamental Category: comp eq
-- statement:
--   The Fundamental Category construction uses the comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fundamental_category.lean#L157-L158
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fundamental_category.lean#L157-L158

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

theorem FundamentalCategory.comp_eq (x y z : FundamentalCategory X) (p : x ⟶ y) (q : y ⟶ z) :
    p ≫ q = p.comp q := by sorry
