-- Prove2me | Theorems.hex_26.hex_7f.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_ofReal_eventProbability
-- name    : QEC.Coding.ProbabilisticConstruction.Resampling.ofReal_eventProbability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-09T19:23:31.160821+00:00
-- url     : https://prove2.me/theorems/267ff572-6edf-48df-9d38-8ef2a9b14c13
-- title:
--   Resampling: of Real event Probability
-- statement:
--   The Resampling construction uses the of Real event Probability property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ProbabilisticConstruction/Resampling/TreeProbability.lean#L70-L73
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ProbabilisticConstruction/Resampling/TreeProbability.lean#L70-L73

import Definitions.hex_6d.hex_38.Def_QEC_Coding_ProbabilisticConstruction_Resampling_ExecutionWitness
import Mathlib.Data.ENNReal.BigOperators
import Definitions.hex_10.hex_8b.Def_QEC_Coding_ProbabilisticConstruction_Resampling_TreeProbability
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (G : SimpleGraph I) [DecidableRel G.Adj]
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {X : V → Type*} [∀ v, MeasurableSpace (X v)]
variable (vars : I → Finset V) (ν : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (ν v)]
variable (bad : ∀ i, Set (∀ v : vars i, X v))

theorem QEC.Coding.ProbabilisticConstruction.Resampling.ofReal_eventProbability (i : I) :
    ENNReal.ofReal (eventProbability vars ν bad i) =
      (Measure.pi ν) (localEvent vars bad i) := by sorry
