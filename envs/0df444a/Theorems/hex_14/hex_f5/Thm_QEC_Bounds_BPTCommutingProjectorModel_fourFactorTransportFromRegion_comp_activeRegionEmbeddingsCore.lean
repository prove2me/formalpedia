-- Prove2me | Theorems.hex_14.hex_f5.Thm_QEC_Bounds_BPTCommutingProjectorModel_fourFactorTransportFromRegion_comp_activeRegionEmbeddingsCore
-- name    : QEC.Bounds.BPTCommutingProjectorModel.fourFactorTransportFromRegion_comp_activeRegionEmbeddingsCore
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-18T00:58:56.7274+00:00
-- url     : https://prove2.me/theorems/14f564f2-6b19-4457-867e-699b4b5324d4
-- title:
--   BPTCommuting Projector Model: four Factor Transport From Region comp active Region Embeddings Core
-- statement:
--   Exact coordinate identity in the cumulative `AB`-first transport presentation.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/Assembly/Embeddings.lean#L177-L225
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/Assembly/Embeddings.lean#L177-L225

import Definitions.hex_8d.hex_5d.Def_QEC_Bounds_BPTDisentangling_Assembly_SelectedEmbeddingCore
import Definitions.hex_09.hex_db.Def_QEC_Bounds_BPTDisentangling_Assembly_ComplementEmbeddingCore
import Definitions.hex_73.hex_61.Def_QEC_Bounds_BPTDisentangling_Assembly_Embeddings
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 4000000

noncomputable def QEC.Bounds.BPTCommutingProjectorModel.fourFactorTransportFromRegion_comp_activeRegionEmbeddingsCore
    (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (bcomponent : isotypicComponents
      (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    (ccomponent : isotypicComponents
      (leftInteractionAlgebra (M.firstCutProjectorMC region))
      (M.fourFactorC region))
    {nB nC : Nat} [NeZero nB] [NeZero nC]
    (WB : Submodule (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    (WC : Submodule (leftInteractionAlgebra (M.firstCutProjectorMC region))
      (M.fourFactorC region))
    (UB : Semantics.UnitaryTransport (bcomponent.1.restrictScalars Complex)
      (Semantics.CompositeSystem (WB.restrictScalars Complex)
        (isotypicLiftedMultiplicity.{0} nB)))
    (UC : Semantics.UnitaryTransport (ccomponent.1.restrictScalars Complex)
      (Semantics.CompositeSystem (WC.restrictScalars Complex)
        (isotypicLiftedMultiplicity.{0} nC))) :
    (M.fourFactorTransportFromRegion region).toLinearEquiv.toLinearMap.comp
        ((M.regionSubsystem region).registerFactorization.symm.toLinearEquiv.toLinearMap.comp
          (TensorProduct.map
            (M.activeSelectedEmbeddingCore region bcomponent WB UB).toLinearMap
            (M.activeComplementEmbeddingCore region ccomponent WC UC).toLinearMap)) =
      (fourFactorJointBCSectorEmbedding (A := M.fourFactorA region)
        (D := M.fourFactorD region) (bcomponent.1.restrictScalars Complex)
        (ccomponent.1.restrictScalars Complex)).comp
        ((M.secondCutJointActiveBlockTransport
          region bcomponent ccomponent WB WC UB UC).symm.toLinearEquiv.toLinearMap.comp
          ((tensorAssociatorUnitary
            (Semantics.CompositeSystem (M.fourFactorA region) (WB.restrictScalars Complex))
            (Semantics.CompositeSystem (isotypicLiftedMultiplicity.{0} nB)
              (WC.restrictScalars Complex))
            (Semantics.CompositeSystem (isotypicLiftedMultiplicity.{0} nC)
              (M.fourFactorD region))).toLinearEquiv.toLinearMap.comp
            (productBlockRegrouping (A := M.fourFactorA region)
              (W := WB.restrictScalars Complex) (N := isotypicLiftedMultiplicity.{0} nB)
              (X := WC.restrictScalars Complex)
              (D := Semantics.CompositeSystem (isotypicLiftedMultiplicity.{0} nC)
                (M.fourFactorD region))).symm.toLinearEquiv.toLinearMap)) := by sorry
