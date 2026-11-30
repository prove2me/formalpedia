-- Prove2me | Theorems.hex_1e.hex_df.Thm_Dipath_covered_covered_cast_iff
-- name    : Dipath.covered.covered_cast_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:12.307+00:00
-- url     : https://prove2.me/theorems/1edf3657-c15e-543f-8418-8b6ee1ba9c3c
-- title:
--   covered: covered cast iff
-- statement:
--   The covered construction uses the covered cast iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L66-L67
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L66-L67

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

theorem Dipath.covered.covered_cast_iff {x₀' x₁' : X}  (γ : Dipath x₀ x₁) (hX : X₀ ∪ X₁ = univ) (hx₀ : x₀' = x₀) (hx₁ : x₁' = x₁) :
    covered hX γ ↔ covered hX (γ.cast hx₀ hx₁) := by sorry
