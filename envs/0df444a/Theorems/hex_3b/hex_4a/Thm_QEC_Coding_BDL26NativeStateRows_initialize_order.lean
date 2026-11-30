-- Prove2me | Theorems.hex_3b.hex_4a.Thm_QEC_Coding_BDL26NativeStateRows_initialize_order
-- name    : QEC.Coding.BDL26NativeStateRows.initialize_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T04:24:44.587379+00:00
-- url     : https://prove2.me/theorems/3b4a2cc4-d2b1-43ef-95ca-5e1b4d64af55
-- title:
--   BDL26 Native State Rows: initialize order
-- statement:
--   The BDL26 Native State Rows construction uses the initialize order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeStateRows.lean#L478-L480
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeStateRows.lean#L478-L480

import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
import Definitions.hex_48.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_VariableRelabeling
import Definitions.hex_76.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeStateRows
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeStateRows
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem QEC.Coding.BDL26NativeStateRows.initialize_order (S : OddScale) (n : ℕ) (T : Samples (Index S n)) :
    (initializeQ S n T).value.map Prod.fst=indices (count S n) := by sorry
