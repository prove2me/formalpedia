-- Prove2me | Theorems.hex_2e.hex_0a.Thm_SquareMaximality_Boundary_BoundaryRootedRunForest_reaches_boundary_root
-- name    : SquareMaximality.Boundary.BoundaryRootedRunForest.reaches_boundary_root
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:20.193572+00:00
-- url     : https://prove2.me/theorems/2e0a25b4-ab01-54fd-ac0c-20e2d8ff6ef7
-- title:
--   Boundary Rooted Run Forest: reaches boundary root
-- statement:
--   Every vertex reaches a geometrically admissible root in its graph component.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L66-L79
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L66-L79

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open SquareMaximality.Boundary.BoundaryRootedRunForest
variable {R S : ℕ} {V : Finset LatticePoint}

theorem SquareMaximality.Boundary.BoundaryRootedRunForest.reaches_boundary_root (F : BoundaryRootedRunForest R S V)
    (v : RunVertex R S V) :
    ∃ r, (fullVerticalRunGraph R S V).Reachable v r ∧ IsBoundaryRoot r := by sorry
