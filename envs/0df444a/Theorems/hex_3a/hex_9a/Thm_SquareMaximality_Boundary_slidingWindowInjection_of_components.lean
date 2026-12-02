-- Prove2me | Theorems.hex_3a.hex_9a.Thm_SquareMaximality_Boundary_slidingWindowInjection_of_components
-- name    : SquareMaximality.Boundary.slidingWindowInjection_of_components
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:20.166562+00:00
-- url     : https://prove2.me/theorems/3a9a5cce-746b-5135-8a31-92d8d2e4714f
-- title:
--   Boundary: sliding Window Injection of components
-- statement:
--   The manuscript's component hypothesis alone therefore produces the
--   sliding-window injection.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L595-L598
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L595-L598

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.slidingWindowInjection_of_components {R S p : ℕ} {V : Finset LatticePoint}
    (hcomp : BoundaryRootedComponents R S V) :
    SlidingWindowInjection R S p V := by sorry
