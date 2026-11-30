-- Prove2me | Theorems.hex_1a.hex_c3.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_3_5
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_3_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:39:37.609773+00:00
-- url     : https://prove2.me/theorems/1ac3bee3-1b5e-4b57-be18-7ce69dca93ef
-- title:
--   Why24 Appendix ANF: source Coefficient triple 0 3 5
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 0 3 5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part02.lean#L15-L17
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part02.lean#L15-L17

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_7d.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part02
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_3_5 :
    sourceTripleCoefficient 0 3 5 = cubicGateCoefficient 0 3 5 := by sorry
