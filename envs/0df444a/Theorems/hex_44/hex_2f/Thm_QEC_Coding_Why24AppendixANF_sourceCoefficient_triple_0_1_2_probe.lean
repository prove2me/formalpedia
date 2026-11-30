-- Prove2me | Theorems.hex_44.hex_2f.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_1_2_probe
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_2_probe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:35:42.483527+00:00
-- url     : https://prove2.me/theorems/442f3857-9780-4ae1-9462-56eb3b0ceada
-- title:
--   Why24 Appendix ANF: source Coefficient triple 0 1 2 probe
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 0 1 2 probe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Probe.lean#L10-L12
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Probe.lean#L10-L12

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_fb.hex_68.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Probe
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_2_probe :
    sourceTripleCoefficient 0 1 2 = cubicGateCoefficient 0 1 2 := by sorry
