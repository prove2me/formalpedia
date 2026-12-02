-- Prove2me | solution 1 for QEC.Distillation.bk15IdealReturnedHOutput_eq_hMagicState
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:27:31.010459+00:00
-- url     : https://prove2.me/submissions/cc028f11-4f34-4a33-81f0-0c83139b644a

import Theorems.hex_a5.hex_65.Thm_QEC_Distillation_BK15_Threshold_bk15RawZeroEndpoint_is_ideal
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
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

/- Adapted from QudeLeap/Lean-QECert (Apache-2.0), commit 4a64933303628b4f94c4567347e86636853f64a4, QEC/Distillation/MagicStateThreshold/Universality.lean. Changes: platform dependency imports, fresh private helper names, and top-level solution name. -/
private theorem rt_densityOperator_ext
    {rho sigma : DensityOperator QubitSpace}
    (h : rho.toOperator = sigma.toOperator) : rho = sigma := by
  cases rho
  cases sigma
  cases h
  rfl

theorem solution :
    BK15.Threshold.bk15IdealReturnedHOutput = hMagicState := by
  apply rt_densityOperator_ext
  rw [BK15.Threshold.bk15IdealReturnedHOutput,
    BK15.Threshold.bk15RawZeroEndpoint_is_ideal,
    BK15.NoisyInput.aZeroDensity, BK15.NoisyInput.sourceA0Density,
    UnitaryTransport.conjDensity_toOperator]
  exact BK15.NoisyInput.sourceA0Transport.symm_conjOperator_conjOperator _
