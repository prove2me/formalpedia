-- Prove2me | Theorems.hex_47.hex_93.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_0_3
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_0_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:25:55.080713+00:00
-- url     : https://prove2.me/theorems/47932567-a74d-4009-9a8b-5aa3f80d1c55
-- title:
--   Why24 Appendix ANF: source Coefficient pair 0 3
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 0 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartA.lean#L25-L27
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartA.lean#L25-L27

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_11.hex_fa.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartA
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_0_3 :
    sourcePairCoefficient 0 3 = quadraticGateCoefficient 0 3 := by sorry
