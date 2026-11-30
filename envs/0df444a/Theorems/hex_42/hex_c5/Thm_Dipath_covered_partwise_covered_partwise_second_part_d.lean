-- Prove2me | Theorems.hex_42.hex_c5.Thm_Dipath_covered_partwise_covered_partwise_second_part_d
-- name    : Dipath.covered_partwise.covered_partwise_second_part_d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:17.522713+00:00
-- url     : https://prove2.me/theorems/42c52664-62f8-5204-897e-4f86accb9afd
-- title:
--   covered partwise: covered partwise second part d
-- statement:
--   Input: (d+1) < (n+1) --> split at (d+1)/(n+1)
--     Let γ be a dipath covered by n+1 parts. Let 0 < k < n+1 be given. Then the second part
--     of γ, split by k/(n+1) is covered by n+1-k parts.
--     Here, k = d.succ, so we don't need the requirement k > 0.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L231-L251
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L231-L251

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

theorem Dipath.covered_partwise.covered_partwise_second_part_d (hX : X₀ ∪ X₁ = Set.univ) {n d : ℕ} (hd_n : d.succ < n.succ) :
    ∀ {x₀ x₁ : X} {γ : Dipath x₀ x₁} (_ : covered_partwise hX γ n),
    covered_partwise hX (SplitDipath.SecondPart γ $ Fraction (Nat.succ_pos n) (le_of_lt hd_n)) (n - d.succ) := by sorry
