-- Prove2me | Theorems.hex_28.hex_21.Thm_SquareMaximality_Dual_interiorPlanarDualityInputOfDeletionComplementLaws
-- name    : SquareMaximality.Dual.interiorPlanarDualityInputOfDeletionComplementLaws
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:59:07.163889+00:00
-- url     : https://prove2.me/theorems/2821a34d-4828-539d-8e46-f66e8ad9a26d
-- title:
--   Dual: interior Planar Duality Input Of Deletion Complement Laws
-- statement:
--   The explicit face-star event family needs no additional forest or
--   component-spanning input: both facts follow from the rectangular geometry.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1277-L1289
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1277-L1289

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section

theorem SquareMaximality.Dual.interiorPlanarDualityInputOfDeletionComplementLaws
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (hRectangle : RectangleTreeComplementLaw (R + 1) (S + 1))
    (hDeletion : VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i)) :
    InteriorPlanarDualityInput A R S i := by sorry
