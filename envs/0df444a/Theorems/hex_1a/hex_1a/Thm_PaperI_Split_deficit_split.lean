-- Prove2me | Theorems.hex_1a.hex_1a.Thm_PaperI_Split_deficit_split
-- name    : PaperI.Split.deficit_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:28.003218+00:00
-- url     : https://prove2.me/theorems/1a1a4345-7559-4b33-b0df-478701b5381c
-- title:
--   Split: deficit split
-- statement:
--   **(paso 5)** H/L split (elementary): `Σ min{κ,1} − Σ_{e∈H}(1−κ) = Σ_e κ`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1130-L1152
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1130-L1152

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

theorem PaperI.Split.deficit_split :
    (∑ e : CliqueEdge G, min (kappa G e) 1) - (∑ e ∈ Hi G, (1 - kappa G e))
      = ∑ e : CliqueEdge G, kappa G e := by sorry
