-- Prove2me | Theorems.hex_1a.hex_10.Thm_GlobalTheory_exists_localUniformizer_and_order
-- name    : GlobalTheory.exists_localUniformizer_and_order
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:18.275493+00:00
-- url     : https://prove2.me/theorems/1a10a8b8-6c86-5780-aea1-6a4bbaf472b2
-- title:
--   Global Theory: exists local Uniformizer and order
-- statement:
--   The Global Theory construction uses the exists local Uniformizer and order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureHeightOneUniformizerRamificationA.lean#L8-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureHeightOneUniformizerRamificationA.lean#L8-L57

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_74.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureHeightOneUniformizerRamificationA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory

theorem GlobalTheory.exists_localUniformizer_and_order {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] (Q : Ideal B) [Q.IsPrime] (hQ : Q.height = 1)
    (x : B) (hx0 : x ≠ 0) (hxQ : x ∈ Q) :
    ∃ (s : B) (e : ℕ), 1 ≤ e ∧ s ∈ Q ∧ (∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) ∧
      (∃ a r : B, a ∉ Q ∧ r ∉ Q ∧ r * x = a * s ^ e) := by sorry
