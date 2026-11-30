-- Prove2me | Theorems.hex_25.hex_11.Thm_QEC_Distillation_HH18Parameterized_decodedRetryPoolProtocolPathEnoughMassAux_le_one
-- name    : QEC.Distillation.HH18Parameterized.decodedRetryPoolProtocolPathEnoughMassAux_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T20:09:52.88333+00:00
-- url     : https://prove2.me/theorems/2511df65-79b5-4d8d-96a2-59eaafd51517
-- title:
--   HH18 Parameterized: decoded Retry Pool Protocol Path Enough Mass Aux le one
-- statement:
--   Every recursively accumulated physical enough-event mass is at most the
--   complete root Born mass.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Paths/BranchOperator.lean#L177-L247
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Paths/BranchOperator.lean#L177-L247

import Definitions.hex_aa.hex_0c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Paths_SuccessEvent
import Definitions.hex_ed.hex_73.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_SuccessMassRecurrence
import Definitions.hex_a3.hex_64.Def_QEC_Semantics_Instruments_Sequential_NestedFilteredMarginalBranchOperator
import Definitions.hex_60.hex_45.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Paths_BranchOperator
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open Semantics.FiniteInstrument
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite

theorem QEC.Distillation.HH18Parameterized.decodedRetryPoolProtocolPathEnoughMassAux_le_one
    {w r m : Nat} (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon)
    (z q : Nat)
    (rhoUnit : DensityOperator
      (tensorPowerCarrier (PhysicalRegister m w) 0)) :
    ∀ (stage : Nat) (hstage : stage < z)
      (path : routedDepthOutputSlots m w stage),
      decodedRetryPoolProtocolPathEnoughMassAux
        h hdegree epsilon hsmall z q rhoUnit stage hstage path ≤ 1 := by sorry
