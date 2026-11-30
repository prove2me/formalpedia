-- Prove2me | Theorems.hex_42.hex_b3.Thm_QEC_Distillation_HH18Parameterized_decodedRetryPoolBackwardSchedule_terminal
-- name    : QEC.Distillation.HH18Parameterized.decodedRetryPoolBackwardSchedule_terminal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T17:08:46.726066+00:00
-- url     : https://prove2.me/theorems/42b3bcb5-e0e6-449c-87e9-d9b5be8e7c58
-- title:
--   HH18 Parameterized: decoded Retry Pool Backward Schedule terminal
-- statement:
--   The terminal stage carries precisely the requested number of accepted
--   blocks.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Schedule/BackwardSchedule.lean#L43-L47
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Schedule/BackwardSchedule.lean#L43-L47

import Definitions.hex_b0.hex_6c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Schedule_DyadicSlack
import Definitions.hex_7e.hex_66.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Schedule_BackwardSchedule
set_option autoImplicit false
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding
open Coding.ReedMuller Coding.PuncturedReedMuller
attribute [local instance 100] Fintype.ofFinite

theorem QEC.Distillation.HH18Parameterized.decodedRetryPoolBackwardSchedule_terminal (m w z q : Nat) (hz : 0 < z) :
    decodedRetryPoolBackwardSchedule m w z q ⟨z - 1, by omega⟩ = q := by sorry
