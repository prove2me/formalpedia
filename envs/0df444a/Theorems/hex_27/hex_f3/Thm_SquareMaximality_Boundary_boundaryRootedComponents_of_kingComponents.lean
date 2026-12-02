-- Prove2me | Theorems.hex_27.hex_f3.Thm_SquareMaximality_Boundary_boundaryRootedComponents_of_kingComponents
-- name    : SquareMaximality.Boundary.boundaryRootedComponents_of_kingComponents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:49.589643+00:00
-- url     : https://prove2.me/theorems/27f32359-be80-50ae-945e-ba24fb31ab07
-- title:
--   Boundary: boundary Rooted Components of king Components
-- statement:
--   If every king component of `V` meets the rectangle perimeter, then every
--   component of the full vertical-run graph has an admissible root.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean#L276-L298
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean#L276-L298

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.boundaryRootedComponents_of_kingComponents
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S)
    (hperimeter : ∀ p : {z // z ∈ V}, ∃ q : {z // z ∈ V},
      IsPerimeter R S q.1 ∧ (kingGraph V).Reachable p q) :
    BoundaryRootedComponents R S V := by sorry
