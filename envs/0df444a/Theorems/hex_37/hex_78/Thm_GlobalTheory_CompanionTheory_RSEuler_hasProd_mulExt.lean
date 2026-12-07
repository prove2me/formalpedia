-- Prove2me | Theorems.hex_37.hex_78.Thm_GlobalTheory_CompanionTheory_RSEuler_hasProd_mulExt
-- name    : GlobalTheory.CompanionTheory.RSEuler.hasProd_mulExt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:28.173528+00:00
-- url     : https://prove2.me/theorems/37788800-fba3-571d-9ebd-ee240d15397e
-- title:
--   RSEuler: has Prod mul Ext
-- statement:
--   The RSEuler construction uses the has Prod mul Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L119-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L119-L126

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

theorem GlobalTheory.CompanionTheory.RSEuler.hasProd_mulExt (h : ℕ → ℕ → ℂ) (σ : ℝ) (hσ : 1 < σ) (h0 : ∀ p, h p 0 = 1)
    (hb : ∀ p, p.Prime → ∀ n : ℕ, ‖h p n‖ ≤ ((n : ℝ) + 1) ^ 2 * (p : ℝ) ^ (-(n * σ))) :
    HasProd (fun p : Nat.Primes => ∑' e, h p e) (∑' m, mulExt h m) := by sorry
