-- Prove2me | Theorems.hex_31.hex_59.Thm_Dipath_covered_partwise_covered_partwise_of_equal
-- name    : Dipath.covered_partwise.covered_partwise_of_equal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:12.362382+00:00
-- url     : https://prove2.me/theorems/31596721-4097-5ab5-a0e5-4910c4020a00
-- title:
--   covered partwise: covered partwise of equal
-- statement:
--   The covered partwise construction uses the covered partwise of equal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L94-L95
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L94-L95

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
open covered
open Dipath.covered_partwise

theorem Dipath.covered_partwise.covered_partwise_of_equal (hX : X₀ ∪ X₁ = Set.univ) {x₀ x₁ : X} {γ₁ γ₂ : Dipath x₀ x₁} {n m : ℕ} (h : γ₁ = γ₂) (h' : n = m) (hγ₁ : covered_partwise hX γ₁ n) :
  covered_partwise hX γ₂ m := by sorry
