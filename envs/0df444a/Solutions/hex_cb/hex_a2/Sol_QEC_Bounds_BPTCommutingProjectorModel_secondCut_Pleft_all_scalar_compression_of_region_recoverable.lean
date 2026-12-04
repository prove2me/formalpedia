-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_all_scalar_compression_of_region_recoverable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:33:39.954441+00:00
-- url     : https://prove2.me/submissions/ad4ac95b-ed88-4298-9604-e3e7abe027c5

import Definitions.hex_80.hex_a9.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_LeftProbe
import Definitions.hex_8a.hex_17.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_LeftPhysical
import Theorems.hex_a3.hex_86.Thm_QEC_Bounds_BPTCommutingProjectorModel_secondCut_Pleft_all_scalar_compression_of_region_recoverable_QECertTyped
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 12000000
theorem solution
    (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (hcode : M.codeSpace.carrier ≠ ⊥)
    (hM : M.RegionErasureRecoverable region)
    (component : isotypicComponents
      (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    {n : Nat} [NeZero n]
    (W : Submodule (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region)) :
    let A := M.fourFactorA region
    let H := component.1.restrictScalars Complex
    let W0 := W.restrictScalars Complex
    let N := isotypicLiftedMultiplicity.{0} n
    let CD := Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region)
    ∀ (U : Semantics.UnitaryTransport H (Semantics.CompositeSystem W0 N))
      (Pleft : Semantics.Operator (Semantics.CompositeSystem A W0))
      (Qright : Semantics.Operator (Semantics.CompositeSystem N CD)),
      M.secondCutCodeLift region * M.secondCutSectorLift region component =
          M.secondCutCodeLift region →
      (unitaryLTensor A U).conjOperator
          (overlapProjectorOnIsotypicComponent
            (M.fourFactorProjectorABLocal region) component) =
          rightTensorExtensionAfterLeft A W0 N Pleft →
      (unitaryRTensor U CD).conjOperator
          (overlapRightProjectorOnIsotypicComponent
            (M.fourFactorProjectorABLocal region) (M.secondCutProjectorBbarM region) component) =
          leftTensorExtensionBeforeRight W0 N CD Qright →
      ∀ X : Semantics.Operator (Semantics.CompositeSystem A W0),
        ∃ scalar : Complex, Pleft * X * Pleft = scalar • Pleft := by
  first
    | (apply QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_all_scalar_compression_of_region_recoverable_QECertTyped; done)
    | (apply QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_all_scalar_compression_of_region_recoverable_QECertTyped; all_goals (first | assumption | rfl | simp only []))
