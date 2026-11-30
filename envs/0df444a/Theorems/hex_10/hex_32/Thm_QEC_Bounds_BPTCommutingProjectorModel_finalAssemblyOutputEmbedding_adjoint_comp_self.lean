-- Prove2me | Theorems.hex_10.hex_32.Thm_QEC_Bounds_BPTCommutingProjectorModel_finalAssemblyOutputEmbedding_adjoint_comp_self
-- name    : QEC.Bounds.BPTCommutingProjectorModel.finalAssemblyOutputEmbedding_adjoint_comp_self
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-18T07:03:27.517455+00:00
-- url     : https://prove2.me/theorems/1032743f-5f8a-429a-934c-6fdf1389b5dd
-- title:
--   BPTCommuting Projector Model: final Assembly Output Embedding adjoint comp self
-- statement:
--   The BPTCommuting Projector Model construction uses the final Assembly Output Embedding adjoint comp self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Transport/IsometryRealization.lean#L29-L59
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Transport/IsometryRealization.lean#L29-L59

import Definitions.hex_10.hex_33.Def_QEC_Bounds_BPTSeparatedUnion_Transport_IsometryCore
import Definitions.hex_28.hex_c1.Def_QEC_Bounds_BPTSeparatedUnion_Transport_IsometryRealization
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 900000

noncomputable def QEC.Bounds.BPTCommutingProjectorModel.finalAssemblyOutputEmbedding_adjoint_comp_self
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
    let Eout := M.finalAssemblyOutputEmbedding region bcomponent ccomponent WB WC UB UC
    (LinearMap.adjoint Eout).comp Eout =
      (1 : Semantics.Operator
        (Semantics.CompositeSystem
          (Semantics.CompositeSystem
            (Semantics.CompositeSystem (M.fourFactorA region) (WB.restrictScalars Complex))
            (isotypicLiftedMultiplicity.{0} nB))
          (Semantics.CompositeSystem (WC.restrictScalars Complex)
            (Semantics.CompositeSystem (isotypicLiftedMultiplicity.{0} nC)
              (M.fourFactorD region))))) := by sorry
