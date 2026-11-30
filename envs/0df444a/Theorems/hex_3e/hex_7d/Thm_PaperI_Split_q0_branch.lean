-- Prove2me | Theorems.hex_3e.hex_7d.Thm_PaperI_Split_q0_branch
-- name    : PaperI.Split.q0_branch
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:58.911445+00:00
-- url     : https://prove2.me/theorems/3e7d5fc1-fe42-4790-81ec-eadb88b9af41
-- title:
--   Split: q0 branch
-- statement:
--   **(§7 tail)** `q = 0` branch: `κ = 0`, `M(0) = 0` (p≤2) or `p(p−1)/6` (p≥3), both `≥ R(p,0)−p/2`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L941-L968
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L941-L968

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

theorem PaperI.Split.q0_branch (hq : G.q = 0) :
    (Rq (G.p : ℚ) 0 : ℝ) - (G.p : ℝ) / 2 ≤ G.Mcov := by sorry
