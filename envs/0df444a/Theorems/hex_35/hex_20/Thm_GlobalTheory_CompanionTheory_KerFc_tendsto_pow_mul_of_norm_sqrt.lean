-- Prove2me | Theorems.hex_35.hex_20.Thm_GlobalTheory_CompanionTheory_KerFc_tendsto_pow_mul_of_norm_sqrt
-- name    : GlobalTheory.CompanionTheory.KerFc.tendsto_pow_mul_of_norm_sqrt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:04:22.139464+00:00
-- url     : https://prove2.me/theorems/35201c71-6e0d-5fbf-9a74-e8297228c1f5
-- title:
--   Ker Fc: tendsto pow mul of norm sqrt
-- statement:
--   The Ker Fc construction uses the tendsto pow mul of norm sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidFactorization.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidFactorization.lean#L35-L48

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_bb.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc

theorem GlobalTheory.CompanionTheory.KerFc.tendsto_pow_mul_of_norm_sqrt {h : C₀(ℝ, ℂ)} (hr : Rapid h) {k : ℝ → ℂ}
    (hn : ∀ y, ‖k y‖ = Real.sqrt ‖h y‖) (m : ℕ) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ m * k y) (cocompact ℝ) (𝓝 0) := by sorry
