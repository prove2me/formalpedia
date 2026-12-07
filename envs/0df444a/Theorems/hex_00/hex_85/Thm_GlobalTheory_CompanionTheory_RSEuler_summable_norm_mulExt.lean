-- Prove2me | Theorems.hex_00.hex_85.Thm_GlobalTheory_CompanionTheory_RSEuler_summable_norm_mulExt
-- name    : GlobalTheory.CompanionTheory.RSEuler.summable_norm_mulExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:42.847072+00:00
-- url     : https://prove2.me/theorems/0085e3b8-9b85-5b08-a36a-902ef4168361
-- title:
--   RSEuler: summable norm mul Ext
-- statement:
--   The RSEuler construction uses the summable norm mul Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L59-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L59-L117

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Nat Finset

theorem GlobalTheory.CompanionTheory.RSEuler.summable_norm_mulExt (h : ℕ → ℕ → ℂ) (σ : ℝ) (hσ : 1 < σ) (h0 : ∀ p, h p 0 = 1)
    (hb : ∀ p, p.Prime → ∀ n : ℕ, ‖h p n‖ ≤ ((n : ℝ) + 1) ^ 2 * (p : ℝ) ^ (-(n * σ))) :
    Summable fun m => ‖mulExt h m‖ := by sorry
