-- Prove2me | Theorems.hex_07.hex_5c.Thm_P2M_GlobalTheory_T_exists_biinvariant_probability_on_compact_subgroup__d8458d8cffb3
-- name    : P2M_GlobalTheory_T_exists_biinvariant_probability_on_compact_subgroup__d8458d8cffb3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:21.728175+00:00
-- url     : https://prove2.me/theorems/075ca160-0d70-5fc3-9032-993028242c1f
-- title:
--   P2 M Global Theory T exists biinvariant probability on compact subgroup  d8458d8cffb3: P2 M Global Theory T exists biinvariant probability on compact subgroup  d8458d8cffb3
-- statement:
--   The P2 M Global Theory T exists biinvariant probability on compact subgroup  d8458d8cffb3 construction uses the P2 M Global Theory T exists biinvariant probability on compact subgroup  d8458d8cffb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsBiinvariantProbabilityOnCompactSubgroupStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsBiinvariantProbabilityOnCompactSubgroupStatement.lean#L8-L9

import Mathlib
import Definitions.hex_39.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBiinvariantProbabilityOnCompactSubgroup
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_ba.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBiinvariantProbabilityOnCompactSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_biinvariant_probability_on_compact_subgroup__d8458d8cffb3 : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G), IsCompact (K : Set G) → ∃ mK : Measure G, IsProbabilityMeasure mK ∧ mK (K : Set G)ᶜ = 0 ∧ (∀ k ∈ K, Measure.map (fun x => k * x) mK = mK) ∧ ∀ k ∈ K, Measure.map (fun x => x * k) mK = mK := by sorry

alias «GlobalTheory».«T».«exists_biinvariant_probability_on_compact_subgroup'» := P2M_GlobalTheory_T_exists_biinvariant_probability_on_compact_subgroup__d8458d8cffb3
