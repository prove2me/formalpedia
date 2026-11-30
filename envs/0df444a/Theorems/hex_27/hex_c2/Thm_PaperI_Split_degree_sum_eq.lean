-- Prove2me | Theorems.hex_27.hex_c2.Thm_PaperI_Split_degree_sum_eq
-- name    : PaperI.Split.degree_sum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:54.527626+00:00
-- url     : https://prove2.me/theorems/27c2b3ce-9f50-4ff3-8d6d-eb8d2f41f0ee
-- title:
--   Split: degree sum eq
-- statement:
--   Degree-sum identity `Σ_v d_v = b≥2 + b₁` (per-vertex case split on `card ∈ {0,1,≥2}`).
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L361-L364
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L361-L364

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.degree_sum_eq : ∑ v : G.ι, (G.N v).card = G.bge2 + G.b1 := by sorry
