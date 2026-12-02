-- Prove2me | Theorems.hex_2d.hex_c2.Thm_SquareMaximality_Dual_interiorEventBlock_isEdgeForest
-- name    : SquareMaximality.Dual.interiorEventBlock_isEdgeForest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:59:02.975154+00:00
-- url     : https://prove2.me/theorems/2dc21801-c5f5-5172-9158-0e8999e3ce2d
-- title:
--   Dual: interior Event Block is Edge Forest
-- statement:
--   Every explicit interior event block is a labelled forest of the ambient
--   rectangular dual.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1155-L1186
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1155-L1186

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

theorem SquareMaximality.Dual.interiorEventBlock_isEdgeForest
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (j : Fin (interiorFaceStarTreeCount R S A i)) :
    (rectangleDual (R + 1) (S + 1)).IsEdgeForest
      (interiorEventBlock R S A i j) := by sorry
