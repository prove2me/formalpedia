-- Prove2me | Theorems.hex_15.hex_ad.Thm_GlobalTheory_T_addFundamentalDomain_measure_eq_of_countable
-- name    : GlobalTheory.T.addFundamentalDomain_measure_eq_of_countable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:20:56.09341+00:00
-- url     : https://prove2.me/theorems/15ad23d9-8895-5978-b73c-ad1e5e88af6a
-- title:
--   T: add Fundamental Domain measure eq of countable
-- statement:
--   The T construction uses the add Fundamental Domain measure eq of countable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AddFundamentalDomainMeasureEqOfCountableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AddFundamentalDomainMeasureEqOfCountableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AddFundamentalDomainMeasureEqOfCountable
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_56.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AddFundamentalDomainMeasureEqOfCountableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.addFundamentalDomain_measure_eq_of_countable : ∀ {V : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V] (μ : Measure V) [μ.IsAddLeftInvariant] (L : Submodule ℤ V) [Countable L] (D D' : Set V), MeasurableSet D → MeasurableSet D' → (∀ v, ∃! l, l ∈ L ∧ v + l ∈ D) → (∀ v, ∃! l, l ∈ L ∧ v + l ∈ D') → μ D = μ D' := by sorry
