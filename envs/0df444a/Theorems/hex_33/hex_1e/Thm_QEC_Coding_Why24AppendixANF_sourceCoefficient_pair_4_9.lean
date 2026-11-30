-- Prove2me | Theorems.hex_33.hex_1e.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_4_9
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_4_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:30:55.030315+00:00
-- url     : https://prove2.me/theorems/331e1b00-961a-4632-9878-8947194ccaec
-- title:
--   Why24 Appendix ANF: source Coefficient pair 4 9
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 4 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartC.lean#L65-L67
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartC.lean#L65-L67

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_4_9 :
    sourcePairCoefficient 4 9 = quadraticGateCoefficient 4 9 := by sorry
