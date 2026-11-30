-- Prove2me | Theorems.hex_33.hex_d8.Thm_Dipath_Dihomotopy_dihomotopicCovered_exists_of_preDihomotopic
-- name    : Dipath.Dihomotopy.dihomotopicCovered_exists_of_preDihomotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:34:47.276533+00:00
-- url     : https://prove2.me/theorems/33d80edb-09e5-574d-8906-c5df0d6b4498
-- title:
--   Dihomotopy: dihomotopic Covered exists of pre Dihomotopic
-- statement:
--   If `γ₁` and `γ₂` are two directed paths paths such that there is some dihomotopy between them,
--     then there are `n m : ℕ` such that `γ₁` and `γ₂` are `n × m`-dihomotopicCovered.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L431-L435
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L431-L435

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

theorem Dipath.Dihomotopy.dihomotopicCovered_exists_of_preDihomotopic (hX : X₀ ∪ X₁ = univ) (h : γ₁.PreDihomotopic γ₂)
  (X₀_open : IsOpen X₀) (X₁_open : IsOpen X₁) :
    ∃ (n m : ℕ), dihomotopicCovered hX γ₁ γ₂ n m := by sorry
