-- Prove2me | Theorems.hex_05.hex_c8.Thm_GlobalTheory_EisM_strip_integrable_rankin
-- name    : GlobalTheory.EisM.strip_integrable_rankin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:12:50.121917+00:00
-- url     : https://prove2.me/theorems/05c87026-0fa4-50bc-8783-04025b1667a8
-- title:
--   Eis M: strip integrable rankin
-- statement:
--   The Eis M construction uses the strip integrable rankin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnStripUnfoldedRankinIntegrand.lean#L16-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnStripUnfoldedRankinIntegrand.lean#L16-L96

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_c2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormCoeffSeqExpDecayAtEveryCuspStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_e9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnImRpowUnitStripBelowOneStatement
import Definitions.hex_b3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnImRpowMulExpUnitStripOneLeStatement
import Definitions.hex_5a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QsBddAboveOneStatement
import Definitions.hex_e0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnSqQExpansionUnitStripLowStatement
import Definitions.hex_ef.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnStripUnfoldedRankinIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.strip_integrable_rankin : ∀ (k e L N : ℕ) (ε : DirichletCharacter ℂ N) (h b : ℕ → ℂ) (s : ℝ), k = 2 * e + 1 → 1 ≤ e → 0 < s → 0 < L → N ∣ L → CF k L (ch ε) h → PolyB b → (Summable fun n : ℕ => ‖b n‖ ^ 2 / (n : ℝ) ^ (2 * (e : ℝ) - 1 + s)) → IntegrableOn (fun τ : ℍ => conj (qs h τ) * qs b τ * ((τ.im ^ ((k : ℝ) + s) : ℝ) : ℂ)) strip := by sorry
