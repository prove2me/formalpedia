-- Prove2me | Theorems.hex_2b.hex_98.Thm_SquareMaximality_Dual_interiorDeletionNatural_reaches_core
-- name    : SquareMaximality.Dual.interiorDeletionNatural_reaches_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:34:37.390778+00:00
-- url     : https://prove2.me/theorems/2b986136-d4ee-5073-bd48-79866eb10192
-- title:
--   Dual: interior Deletion Natural reaches core
-- statement:
--   Every natural-coordinate vertex left by the deletion can reach a genuinely
--   occupied core vertex.  The proof follows a row toward an occupied point; a
--   first step into the deleted king component would force the starting point
--   into that same component.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorTapp.lean#L1253-L1276
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorTapp.lean#L1253-L1276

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

theorem SquareMaximality.Dual.interiorDeletionNatural_reaches_core
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (p : InteriorDeletionNaturalVertex R S A i) :
    ∃ c : Boundary.EncodedCoreVertex R S A,
      (interiorDeletionNaturalGraph R S A i).Reachable p
        (coreToInteriorDeletion R S A i c) := by sorry
