-- Prove2me | Theorems.hex_27.hex_46.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_measurable_encodeTable
-- name    : QEC.Coding.ProbabilisticConstruction.Resampling.VariableRelabeling.measurable_encodeTable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-09T19:33:58.612938+00:00
-- url     : https://prove2.me/theorems/274646ef-b177-4a08-a18b-c5244d441e17
-- title:
--   Variable Relabeling: measurable encode Table
-- statement:
--   The Variable Relabeling construction uses the measurable encode Table property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ProbabilisticConstruction/Resampling/VariableRelabeling.lean#L283-L284
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ProbabilisticConstruction/Resampling/VariableRelabeling.lean#L283-L284

import Definitions.hex_8e.hex_e8.Def_QEC_Coding_ProbabilisticConstruction_Resampling_Termination
import Definitions.hex_3a.hex_53.Def_QEC_Coding_ProbabilisticConstruction_Resampling_TableProbability
import Definitions.hex_50.hex_96.Def_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.Resampling QEC.Coding.ProbabilisticConstruction.Resampling.VariableRelabeling
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal
variable {V A D I X : Type*}
variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable [Fintype I] [LinearOrder I]
variable (u : A ≃ V) (U : I → Finset V) (B : ∀ i, Set (U i → X))
variable [∀ i, DecidablePred (·∈B i)]
variable [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem QEC.Coding.ProbabilisticConstruction.Resampling.VariableRelabeling.measurable_encodeTable : Measurable (encodeTable (X := X) u) := by sorry
