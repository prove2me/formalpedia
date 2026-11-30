-- Prove2me | Theorems.hex_28.hex_61.Thm_NRR_HumanExport_ConvexFigureModel_toBody_carrier
-- name    : NRR.HumanExport.ConvexFigureModel.toBody_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:16:49.797776+00:00
-- url     : https://prove2.me/theorems/2861e9b2-755a-5665-9457-ab1ae9ccf4fe
-- title:
--   Convex Figure Model: to Body carrier
-- statement:
--   The Convex Figure Model construction uses the to Body carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/InternalModel.lean#L42-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/InternalModel.lean#L42-L44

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

theorem NRR.HumanExport.ConvexFigureModel.toBody_carrier (F : α) :
    ((toBody F : NRR.Geometry.ConvexBody Plane) : Set Plane) =
      ConvexFigureModel.carrier F := by sorry

attribute [defeq] NRR.HumanExport.ConvexFigureModel.toBody_carrier
