-- Prove2me | Theorems.hex_19.hex_de.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_6_9
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_6_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:51:36.176473+00:00
-- url     : https://prove2.me/theorems/19de3568-2824-4f95-b34c-f11d7ca5f8a5
-- title:
--   Why24 Appendix ANF: source Coefficient triple 1 6 9
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 1 6 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part08.lean#L20-L22
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part08.lean#L20-L22

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_be.hex_38.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part08
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_6_9 :
    sourceTripleCoefficient 1 6 9 = cubicGateCoefficient 1 6 9 := by sorry
