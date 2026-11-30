-- Prove2me | Theorems.hex_17.hex_19.Thm_QEC_Distillation_HH18Parameterized_routedDepthScheduleActualOutputError_zero_eq
-- name    : QEC.Distillation.HH18Parameterized.routedDepthScheduleActualOutputError_zero_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T20:50:57.809213+00:00
-- url     : https://prove2.me/theorems/17197d43-130c-4911-86ec-4c1d1655d98c
-- title:
--   HH18 Parameterized: routed Depth Schedule Actual Output Error zero eq
-- statement:
--   The depth-zero reached error is the literal physical input rate of the
--   actual routed root state.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L107-L125
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L107-L125

import Definitions.hex_ea.hex_12.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PathYield
import Definitions.hex_ca.hex_eb.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Schedule
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
attribute [local instance 100] Fintype.ofFinite

theorem QEC.Distillation.HH18Parameterized.routedDepthScheduleActualOutputError_zero_eq {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon) :
    routedDepthScheduleActualOutputError h hdegree epsilon hsmall 0 = epsilon.1 := by sorry
