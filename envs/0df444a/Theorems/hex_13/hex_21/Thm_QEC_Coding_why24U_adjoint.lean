-- Prove2me | Theorems.hex_13.hex_21.Thm_QEC_Coding_why24U_adjoint
-- name    : QEC.Coding.why24U_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:18:48.451652+00:00
-- url     : https://prove2.me/theorems/13213fa9-0cd1-4e54-b3b0-d5fa13f2f0c9
-- title:
--   Coding: why24 U adjoint
-- statement:
--   The concrete adjoint of the source diagonal is itself.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/U7Gate.lean#L64-L66
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/U7Gate.lean#L64-L66

import Definitions.hex_23.hex_65.Def_QEC_Coding_QuditQubitConversion_Transport
import Definitions.hex_5e.hex_00.Def_QEC_Coding_QuditQubitConversion_U7Gate
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
open scoped BigOperators

theorem QEC.Coding.why24U_adjoint (β : F1024) (n : ℕ) :
    LinearMap.adjoint (why24U β n) = why24U β n := by sorry
