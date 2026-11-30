-- Prove2me | Theorems.hex_1e.hex_8f.Thm_GlobalTheory_T_eq_of_dominantWeights_lowestAlcove_linked
-- name    : GlobalTheory.T.eq_of_dominantWeights_lowestAlcove_linked
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:22:45.023502+00:00
-- url     : https://prove2.me/theorems/1e8f07b6-d548-5b04-81e6-3a2275f17b10
-- title:
--   T: eq of dominant Weights lowest Alcove linked
-- statement:
--   The T construction uses the eq of dominant Weights lowest Alcove linked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOfDominantWeightsLowestAlcoveLinkedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOfDominantWeightsLowestAlcoveLinkedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_51.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfDominantWeightsLowestAlcoveLinked
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_59.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfDominantWeightsLowestAlcoveLinkedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_of_dominantWeights_lowestAlcove_linked : ∀ (p N : ℕ), p.Prime → ∀ (ν μ : Fin N → ℕ), Antitone ν → Antitone μ → (∀ h : 0 < N, ν ⟨N - 1, by omega⟩ = 0 ∧ μ ⟨0, h⟩ ≤ ν ⟨0, h⟩ ∧ ν ⟨0, h⟩ + (N - 1) ≤ p) → (∀ x : ZMod p, (Finset.univ.filter fun i : Fin N => ((ν i + (N - 1 - i.val) : ℕ) : ZMod p) = x).card = (Finset.univ.filter fun i : Fin N => ((μ i + (N - 1 - i.val) : ℕ) : ZMod p) = x).card) → μ = ν := by sorry
