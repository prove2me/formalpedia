-- Prove2me | Theorems.hex_3c.hex_e4.Thm_QEC_Distillation_HH18Parameterized_routedDepthScheduleExpectedYield_pos
-- name    : QEC.Distillation.HH18Parameterized.routedDepthScheduleExpectedYield_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T20:13:14.213815+00:00
-- url     : https://prove2.me/theorems/3ce4961e-e9e0-435c-8d75-35cb3710fca4
-- title:
--   HH18 Parameterized: routed Depth Schedule Expected Yield pos
-- statement:
--   The actual schedule expected yield is strictly positive.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L290-L296
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L290-L296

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

theorem QEC.Distillation.HH18Parameterized.routedDepthScheduleExpectedYield_pos {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon)
    (depth : Nat) :
    0 < (routedDepthScheduleExpectedYield h hdegree epsilon hsmall depth : ℝ) := by sorry
