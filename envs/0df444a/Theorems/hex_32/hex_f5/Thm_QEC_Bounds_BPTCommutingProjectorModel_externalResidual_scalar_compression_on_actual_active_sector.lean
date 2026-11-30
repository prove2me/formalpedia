-- Prove2me | Theorems.hex_32.hex_f5.Thm_QEC_Bounds_BPTCommutingProjectorModel_externalResidual_scalar_compression_on_actual_active_sector
-- name    : QEC.Bounds.BPTCommutingProjectorModel.externalResidual_scalar_compression_on_actual_active_sector
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-06T06:07:04.759216+00:00
-- url     : https://prove2.me/theorems/32f54cea-97fb-4ab7-b7c4-7ac3260afb78
-- title:
--   BPTCommuting Projector Model: external Residual scalar compression on actual active sector
-- statement:
--   Transport one fixed external-residual probe through the active `C` sector.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/NoCloning/ScalarCompression/ExternalTransport.lean#L27-L195
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/NoCloning/ScalarCompression/ExternalTransport.lean#L27-L195

import Definitions.hex_46.hex_fb.Def_QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_ExternalData
import Definitions.hex_37.hex_f2.Def_QEC_Bounds_BPTDisentangling_NoCloning_ScalarCompression_ExternalTransport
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

theorem QEC.Bounds.BPTCommutingProjectorModel.externalResidual_scalar_compression_on_actual_active_sector
    (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (ccomponent : isotypicComponents
      (leftInteractionAlgebra (M.firstCutProjectorMC region))
      (M.fourFactorC region))
    {nC nB : Nat} [NeZero nC] [NeZero nB]
    (WC : Submodule (leftInteractionAlgebra (M.firstCutProjectorMC region))
      (M.fourFactorC region))
    (UC : Semantics.UnitaryTransport (ccomponent.1.restrictScalars Complex)
      (Semantics.CompositeSystem (WC.restrictScalars Complex)
        (isotypicLiftedMultiplicity.{0} nC)))
    (Qsecond : Semantics.Operator
      (Semantics.CompositeSystem (isotypicLiftedMultiplicity.{0} nB)
        (Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region))))
    (Y : Semantics.Operator (WC.restrictScalars Complex))
    (E : Semantics.Operator (ccomponent.1.restrictScalars Complex))
    (Ephysical : Semantics.Operator (M.fourFactorC region)) (scalar : Complex)
    (hPullback : M.ExternalResidualProbePullback
      region ccomponent WC UC Y E Ephysical)
    (hQ : Qsecond.IsSymmetricProjection)
    (hsupport :
      Qsecond.comp
          (TensorProduct.map (1 : Semantics.Operator (isotypicLiftedMultiplicity.{0} nB))
            (TensorProduct.map
              (leftIsotypicSectorProjector (M.firstCutProjectorMC region) ccomponent)
              (1 : Semantics.Operator (M.fourFactorD region)))) = Qsecond)
    (hscalar : M.PhysicalExternalResidualProbeCompression
      region Qsecond Ephysical scalar) :
    M.ActualExternalResidualProbeCompression
      region ccomponent WC UC Qsecond Y scalar := by sorry
