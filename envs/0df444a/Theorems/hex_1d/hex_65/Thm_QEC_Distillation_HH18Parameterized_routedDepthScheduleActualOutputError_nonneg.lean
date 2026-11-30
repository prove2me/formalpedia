-- Prove2me | Theorems.hex_1d.hex_65.Thm_QEC_Distillation_HH18Parameterized_routedDepthScheduleActualOutputError_nonneg
-- name    : QEC.Distillation.HH18Parameterized.routedDepthScheduleActualOutputError_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T20:50:51.491595+00:00
-- url     : https://prove2.me/theorems/1d657af0-a73f-440e-bd8a-c531eeb8b228
-- title:
--   HH18 Parameterized: routed Depth Schedule Actual Output Error nonneg
-- statement:
--   The finite reached-error maximum is nonnegative because it is attained by
--   a literal nonnegative physical path rate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L81-L90
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Schedule.lean#L81-L90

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

theorem QEC.Distillation.HH18Parameterized.routedDepthScheduleActualOutputError_nonneg {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon)
    (depth : Nat) :
    0 ≤ routedDepthScheduleActualOutputError h hdegree epsilon hsmall depth := by sorry
