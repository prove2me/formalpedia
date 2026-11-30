-- Prove2me | solution 1 for NRR.HumanExport.ConvexFigureModel.carrier_ofBody_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:17:09.725927+00:00
-- url     : https://prove2.me/submissions/76aa917a-97d6-42dd-ad28-b7dd597d25d3

import Mathlib
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel

set_option autoImplicit true
open Set MeasureTheory
noncomputable section
open NRR NRR.HumanExport
open NRR.HumanExport.ConvexFigureModel
variable {α : Type} [ConvexFigureModel α]
namespace NRR.HumanExport.ConvexFigureModel
theorem _root_.solution
    (K : NRR.Geometry.ConvexBody Plane) :
    ConvexFigureModel.carrier (α := α) (ConvexFigureModel.ofBody K) =
      (K : Set Plane) :=
  ConvexFigureModel.carrier_ofBody K
end NRR.HumanExport.ConvexFigureModel
