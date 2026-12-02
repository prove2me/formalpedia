-- Prove2me | Theorems.hex_08.hex_4b.Thm_SquareMaximality_Dual_interiorDeletionConnected_of_hull
-- name    : SquareMaximality.Dual.interiorDeletionConnected_of_hull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:35:18.864319+00:00
-- url     : https://prove2.me/theorems/084b7f3f-b4e8-5e19-8d78-68904705a884
-- title:
--   Dual: interior Deletion Connected of hull
-- statement:
--   Deleting any one canonical interior vacancy component leaves a connected
--   primal grid.  Thus deletion connectivity is not an external input.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorTapp.lean#L1377-L1384
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorTapp.lean#L1377-L1384

import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.interiorDeletionConnected_of_hull
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    InteriorDeletionConnected A R S i := by sorry
