-- Prove2me | Theorems.hex_3f.hex_c9.Thm_GlobalTheory_mem_logSec_iff
-- name    : GlobalTheory.mem_logSec_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:29:53.098284+00:00
-- url     : https://prove2.me/theorems/3fc94e04-3311-5dbf-81fa-d909d20ce773
-- title:
--   Global Theory: mem log Sec iff
-- statement:
--   The Global Theory construction uses the mem log Sec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CartierOperatorLogSections.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CartierOperatorLogSections.lean#L15-L17

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_c6.hex_3a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogCartierRoundingFamily
import Definitions.hex_75.hex_61.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierMapEqExtDImpEqZero
import Definitions.hex_65.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogFormsEqChartForms
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoundedTwistLocalEquationChartStatement
import Definitions.hex_66.hex_fc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierOperatorLogSections
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
open GlobalTheory

theorem GlobalTheory.mem_logSec_iff {X : Scheme.{0}} [IsIntegral X] {Z : Set X} {G : CartierDiv X} {a : ℕ}
    {U : X.Opens} {η : abelian₂ X.functionField} : η ∈ logSec Z G a U ↔ ∀ y ∈ U, η ∈ logAt Z G a y := by sorry
