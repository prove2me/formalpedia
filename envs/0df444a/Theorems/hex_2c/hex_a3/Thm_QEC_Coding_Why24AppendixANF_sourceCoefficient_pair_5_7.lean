-- Prove2me | Theorems.hex_2c.hex_a3.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_5_7
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_5_7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:34:28.784325+00:00
-- url     : https://prove2.me/theorems/2ca36f8f-8620-40f9-bed7-c5138d08b117
-- title:
--   Why24 Appendix ANF: source Coefficient pair 5 7
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 5 7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartD.lean#L20-L22
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartD.lean#L20-L22

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_8b.hex_b1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartD
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_5_7 :
    sourcePairCoefficient 5 7 = quadraticGateCoefficient 5 7 := by sorry
