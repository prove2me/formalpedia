-- Prove2me | Theorems.hex_21.hex_84.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_select_some_bad
-- name    : QEC.Coding.ProbabilisticConstruction.Resampling.select_some_bad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:19:00.240962+00:00
-- url     : https://prove2.me/theorems/21841588-6870-4678-92e3-c258fc44083e
-- title:
--   Resampling: select some bad
-- statement:
--   The Resampling construction uses the select some bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ProbabilisticConstruction/Resampling/Execution.lean#L78-L79
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ProbabilisticConstruction/Resampling/Execution.lean#L78-L79

import Definitions.hex_60.hex_0c.Def_QEC_Coding_ProbabilisticConstruction_LocalLemma
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Finset.Sort
import Definitions.hex_73.hex_bc.Def_QEC_Coding_ProbabilisticConstruction_Resampling_Execution
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory ProbabilityTheory
variable {Ω I : Type*} (B : I → Set Ω) [∀ i, DecidablePred (· ∈ B i)]
variable [Fintype I] [LinearOrder I]

theorem QEC.Coding.ProbabilisticConstruction.Resampling.select_some_bad {ω : Ω} {i : I} (h : select B ω = some i) : ω ∈ B i := by sorry
