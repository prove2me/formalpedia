-- Prove2me | Theorems.hex_00.hex_fc.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_1_2
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:36:43.885098+00:00
-- url     : https://prove2.me/theorems/00fc2191-5c7b-4ef1-8c1e-a207fbe36c33
-- title:
--   Why24 Appendix ANF: source Coefficient triple 0 1 2
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 0 1 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part00.lean#L10-L12
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part00.lean#L10-L12

import Definitions.hex_fb.hex_68.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Probe
import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_2 :
    sourceTripleCoefficient 0 1 2 = cubicGateCoefficient 0 1 2 := by sorry
