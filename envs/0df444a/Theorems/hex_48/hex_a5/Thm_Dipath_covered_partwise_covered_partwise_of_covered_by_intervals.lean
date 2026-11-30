-- Prove2me | Theorems.hex_48.hex_a5.Thm_Dipath_covered_partwise_covered_partwise_of_covered_by_intervals
-- name    : Dipath.covered_partwise.covered_partwise_of_covered_by_intervals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:05.249845+00:00
-- url     : https://prove2.me/theorems/48a5a1e8-a927-5d36-9544-eeb27c16b46a
-- title:
--   covered partwise: covered partwise of covered by intervals
-- statement:
--   A dipath γ that can be covered with n+1 intervals can satisfied `covered_partwise _ γ n`.
--    This is the converse of `covered_by_intervals_of_covered_partwise`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L142-L172
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L142-L172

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

theorem Dipath.covered_partwise.covered_partwise_of_covered_by_intervals {hX : X₀ ∪ X₁ = Set.univ} (n : ℕ) :
    ∀ {x₀ x₁ : X} {γ : Dipath x₀ x₁}, (∀ (i : ℕ) (h : i < (n+1)),
      γ.extend '' Set.Icc ((↑i)/(↑n+1)) ((↑i+1)/(↑n+1)) ⊆ X₀ ∨
      γ.extend '' Set.Icc ((↑i)/(↑n+1)) ((↑i+1)/(↑n+1)) ⊆ X₁) → covered_partwise hX γ n := by sorry
