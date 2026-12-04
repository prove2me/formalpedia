-- Prove2me | Theorems.hex_0a.hex_5b.Thm_GlobalTheory_LogDR_extD_mem_logSec_roundedTwist
-- name    : GlobalTheory.LogDR.extD_mem_logSec_roundedTwist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:13:11.563247+00:00
-- url     : https://prove2.me/theorems/0a5bd7b9-720f-5a3d-98f8-293a72fee15e
-- title:
--   Log DR: ext D mem log Sec rounded Twist
-- statement:
--   The Log DR construction uses the ext D mem log Sec rounded Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/LogSectionsDifferentialClosed.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/LogSectionsDifferentialClosed.lean#L11-L27

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_fb.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ChartFormsDifferentialClosed
import Definitions.hex_65.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogFormsEqChartForms
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoundedTwistLocalEquationChartStatement
import Definitions.hex_30.hex_d4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogSectionsDifferentialClosed
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
open GlobalTheory GlobalTheory.LogDR

theorem GlobalTheory.LogDR.extD_mem_logSec_roundedTwist : ∀ (p : ℕ) [Fact p.Prime] {X : Scheme.{0}} [IsIntegral X] [CharP X.functionField p] {C : Type} [Fintype C] {E : C → CartierDiv X} {n : ℕ} {ι : Type} [LinearOrder ι] (𝒜 : SncAtlas E n ι) (G : CartierDiv X) (r : C → ℕ), (∀ c, r c < p) → ∀ (q : ℕ) (W : X.Opens) (η : abelian₂ X.functionField), η ∈ logSec (suppAll E) (p • G + ∑ c, r c • E c) q W → extD _ η ∈ logSec (suppAll E) (p • G + ∑ c, r c • E c) (q + 1) W := by sorry
