-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.decodedRetryPoolSuccessorOneQubitPreparation_mapDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T20:35:26.70556+00:00
-- url     : https://prove2.me/submissions/d5f180c8-206e-45e7-80d4-532ddba48ba4

import Definitions.hex_4c.hex_18.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Successor_Routing
import Definitions.hex_52.hex_2c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_DepthTwoRouting
import Definitions.hex_30.hex_bb.Def_QEC_Semantics_Instruments_TensorPower_Basis
import Definitions.hex_58.hex_60.Def_QEC_Semantics_Instruments_Registers_Marginal
import Definitions.hex_19.hex_3b.Def_QEC_Semantics_Channels_Instrument
import Definitions.hex_29.hex_5a.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Successor_Preparation
import Theorems.hex_d0.hex_82.Thm_QEC_Distillation_EncodedCode_ImplementsLogicalGate_symm
import Theorems.hex_eb.hex_ff.Thm_QEC_Semantics_DensityOperator_ext_toOperator


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open Semantics.FiniteInstrument
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
namespace QEC.Distillation.HH18Parameterized
theorem _root_.solution
    (rho : DensityOperator QubitSpace) :
    decodedRetryPoolSuccessorOneQubitPreparation.mapDensity rho =
      (OneQubitMagic.phaseShiftTransport (Real.pi / 2)).symm.conjDensity
        (aBasisDephasing.mapDensity rho) := by
  apply DensityOperator.ext_toOperator
  rfl
end QEC.Distillation.HH18Parameterized
