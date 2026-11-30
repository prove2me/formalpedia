-- Prove2me | Theorems.hex_14.hex_c7.Thm_Dipath_covered_partwise_covered_partwise_of_parts
-- name    : Dipath.covered_partwise.covered_partwise_of_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:32:19.375137+00:00
-- url     : https://prove2.me/theorems/14c75e1f-10da-5ceb-8e83-1176c89e4df6
-- title:
--   covered partwise: covered partwise of parts
-- statement:
--   Let γ be a dipath and n ≥ 2:
--     If the first part [0, 1/(n+1)] can be covered with k intervals and the second part [1/(n+1), 1] can be covered with k*n intervals,
--     then the entire path can be covered with k*(n+1) intervals.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L276-L335
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_cover.lean#L276-L335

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

theorem Dipath.covered_partwise.covered_partwise_of_parts (hX : X₀ ∪ X₁ = Set.univ) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k > 0) :
  Π {x₀ x₁ : X} {γ : Dipath x₀ x₁},
    ((covered_partwise hX (SplitDipath.FirstPart γ (Fraction.ofPos (Nat.succ_pos n))) (k - 1)) ∧
    (covered_partwise hX (SplitDipath.SecondPart γ (Fraction.ofPos (Nat.succ_pos n))) (n * k - 1))) →
    (covered_partwise hX γ ((n + 1) * k - 1)) := by sorry
