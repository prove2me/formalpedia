-- Prove2me | Theorems.hex_1b.hex_d5.Thm_PaperI_Split_deficit_algebra
-- name    : PaperI.Split.deficit_algebra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:23.040143+00:00
-- url     : https://prove2.me/theorems/1bd5314e-b741-4c6b-a62e-ff8627767419
-- title:
--   Split: deficit algebra
-- statement:
--   **`deficit_algebra`** (paper (4.7), duality-free): `Σ min{κ,1} + M_r = b≥2/2 + Mcov`.
--       Assembled from `mr_eq`, `deficit_split`, `load_identity`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1156-L1159
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1156-L1159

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

theorem PaperI.Split.deficit_algebra :
    (∑ e : CliqueEdge G, min (kappa G e) 1) + G.Mr = (G.bge2 : ℝ) / 2 + G.Mcov := by sorry
