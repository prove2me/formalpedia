-- Prove2me | Theorems.hex_19.hex_8b.Thm_GlobalTheory_T_lintegral_conj_eq_of_semidirectLatticeDatum
-- name    : GlobalTheory.T.lintegral_conj_eq_of_semidirectLatticeDatum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T06:05:23.021483+00:00
-- url     : https://prove2.me/theorems/198b7ac7-d6a1-56d7-a776-a14f38a02f2c
-- title:
--   T: lintegral conj eq of semidirect Lattice Datum
-- statement:
--   The T construction uses the lintegral conj eq of semidirect Lattice Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralConjEqOfSemidirectLatticeDatumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralConjEqOfSemidirectLatticeDatumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfSemidirectLatticeDatum
import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_23.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfSemidirectLatticeDatumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_conj_eq_of_semidirectLatticeDatum : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N M Λ : Subgroup G) [Countable Λ] (ν : Measure N) (π : Measure M) (DN : Set N) (DM : Set M), SemiLat N M Λ ν π DN DM → ∀ m ∈ M, ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ u : N, f (m * u * m⁻¹) ∂ν = ∫⁻ u : N, f u ∂ν := by sorry
