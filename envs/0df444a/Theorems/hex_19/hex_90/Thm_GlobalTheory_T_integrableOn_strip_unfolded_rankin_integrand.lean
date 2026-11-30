-- Prove2me | Theorems.hex_19.hex_90.Thm_GlobalTheory_T_integrableOn_strip_unfolded_rankin_integrand
-- name    : GlobalTheory.T.integrableOn_strip_unfolded_rankin_integrand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:19:28.989759+00:00
-- url     : https://prove2.me/theorems/19901c95-08c7-56f9-9beb-421b6dde434e
-- title:
--   T: integrable On strip unfolded rankin integrand
-- statement:
--   The T construction uses the integrable On strip unfolded rankin integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnStripUnfoldedRankinIntegrandStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnStripUnfoldedRankinIntegrandStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ef.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnStripUnfoldedRankinIntegrand
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_bd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnStripUnfoldedRankinIntegrandStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrableOn_strip_unfolded_rankin_integrand : ∀ (k e L N : ℕ) (ε : DirichletCharacter ℂ N) (h b : ℕ → ℂ) (s : ℝ), k = 2 * e + 1 → 1 ≤ e → 0 < s → 0 < L → N ∣ L → CF k L (ch ε) h → PolyB b → (Summable fun n : ℕ => ‖b n‖ ^ 2 / (n : ℝ) ^ (2 * (e : ℝ) - 1 + s)) → IntegrableOn (fun τ : ℍ => conj (qs h τ) * qs b τ * ((τ.im ^ ((k : ℝ) + s) : ℝ) : ℂ)) strip := by sorry
