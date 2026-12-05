-- Prove2me | solution 1 for QEC.Distillation.hActualRawTree_ideal_sourceBranch
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:33:48.342631+00:00
-- url     : https://prove2.me/submissions/f0fd5a6f-527b-4f67-9e6e-38f7a3ba3a80

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
import Theorems.hex_c5.hex_c5.Thm_QEC_Distillation_OneQubitMagic_hResourceTransport_hMagicState
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection
private theorem hMagicStepRaw_eq_phaseBranch
    (data : Operator QubitSpace) (coin : Bool) :
    hStepRaw hMagicState coin data =
      phaseBranchRaw (phaseStateDensity (-Real.pi / 4)).toOperator data coin := by
  have hsource := congrArg DensityOperator.toOperator hResourceTransport_hMagicState
  change hResourceTransport.conjOperator hMagicState.toOperator =
    (phaseStateDensity (-Real.pi / 4)).toOperator at hsource
  simp only [hStepRaw]
  change phaseBranchRaw (hResourceTransport.conjOperator hMagicState.toOperator)
    data coin = _
  rw [hsource]
theorem solution
    (rho : DensityOperator QubitSpace) :
    ∀ coin,
      hStepRaw hMagicState coin rho.toOperator =
        phaseBranchRaw (phaseStateDensity (-Real.pi / 4)).toOperator rho.toOperator coin := by
  intro coin
  exact hMagicStepRaw_eq_phaseBranch rho.toOperator coin
