-- Prove2me | Theorems.hex_10.hex_ac.Thm_Dipath_covered_covered_of_extended_image_subset
-- name    : Dipath.covered.covered_of_extended_image_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:03.322839+00:00
-- url     : https://prove2.me/theorems/10ac8bce-e093-5e71-9d58-fade02aeb312
-- title:
--   covered: covered of extended image subset
-- statement:
--   The covered construction uses the covered of extended image subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L33-L36
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L33-L36

import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
import Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Definitions.hex_20.hex_65.Def_Lean4_path_cover
set_option autoImplicit true
open Set
open scoped unitInterval
noncomputable section
open Dipath
variable {X : dTopCat} {X₀ X₁ : Set X}
open Dipath.covered
variable {x₀ x₁ : X}

theorem Dipath.covered.covered_of_extended_image_subset (γ : Dipath x₀ x₁) (hX : X₀ ∪ X₁ = univ) (hγ : γ.extend '' I ⊆ X₀ ∨ γ.extend '' I ⊆ X₁) :
    covered hX γ := by sorry
