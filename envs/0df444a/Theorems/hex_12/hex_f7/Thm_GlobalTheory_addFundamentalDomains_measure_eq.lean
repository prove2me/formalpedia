-- Prove2me | Theorems.hex_12.hex_f7.Thm_GlobalTheory_addFundamentalDomains_measure_eq
-- name    : GlobalTheory.addFundamentalDomains_measure_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:36:49.291132+00:00
-- url     : https://prove2.me/theorems/12f7677c-e1af-4791-92f5-9978f212ad93
-- title:
--   Global Theory: add Fundamental Domains measure eq
-- statement:
--   The Global Theory construction uses the add Fundamental Domains measure eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AddFundamentalDomainMeasureEqOfCountable.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AddFundamentalDomainMeasureEqOfCountable.lean#L7-L25

import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AddFundamentalDomainMeasureEqOfCountable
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
open GlobalTheory

theorem GlobalTheory.addFundamentalDomains_measure_eq : ∀ {V : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V] (μ : Measure V) [μ.IsAddLeftInvariant] (L : Submodule ℤ V) [Countable L] (D D' : Set V), MeasurableSet D → MeasurableSet D' → (∀ v, ∃! l, l ∈ L ∧ v + l ∈ D) → (∀ v, ∃! l, l ∈ L ∧ v + l ∈ D') → μ D = μ D' := by sorry
