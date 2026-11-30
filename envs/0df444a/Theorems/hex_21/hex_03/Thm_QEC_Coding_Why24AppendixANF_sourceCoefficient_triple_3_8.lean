-- Prove2me | Theorems.hex_21.hex_03.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_3_8
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T13:53:40.055052+00:00
-- url     : https://prove2.me/theorems/2103809f-98d3-4682-b977-1a58cc8a7510
-- title:
--   Why24 Appendix ANF: source Coefficient triple 3 8
-- statement:
--   Cubic coefficient certificate with fixed first indices 3, 8.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part13.lean#L87-L109
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part13.lean#L87-L109

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_d0.hex_84.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part13
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_3_8 (third : Fin 10)
    (hlt : (8 : Fin 10) < third) :
    sourceTripleCoefficient 3 8 third = cubicGateCoefficient 3 8 third := by sorry
