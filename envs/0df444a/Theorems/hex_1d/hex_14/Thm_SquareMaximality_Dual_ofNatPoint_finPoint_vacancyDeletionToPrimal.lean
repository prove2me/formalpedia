-- Prove2me | Theorems.hex_1d.hex_14.Thm_SquareMaximality_Dual_ofNatPoint_finPoint_vacancyDeletionToPrimal
-- name    : SquareMaximality.Dual.ofNatPoint_finPoint_vacancyDeletionToPrimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:33.765155+00:00
-- url     : https://prove2.me/theorems/1d1422b7-58b3-5959-a3d9-99e36151b48f
-- title:
--   Dual: of Nat Point fin Point vacancy Deletion To Primal
-- statement:
--   Converting a retained coordinate to `Fin` coordinates and back returns
--   the original integer point.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L4595-L4608
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L4595-L4608

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype

theorem SquareMaximality.Dual.ofNatPoint_finPoint_vacancyDeletionToPrimal
    {R S : ℕ} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (p : {p : Point // p ∈ D}) :
    Boundary.ofNatPoint (finPoint (vacancyDeletionToPrimal hD p)) = p.1 := by sorry
