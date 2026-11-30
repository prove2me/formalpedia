-- Prove2me | Theorems.hex_3a.hex_8f.Thm_GlobalTheory_CompanionTheory_KerFc_exists_rapid_of_norm_sqrt
-- name    : GlobalTheory.CompanionTheory.KerFc.exists_rapid_of_norm_sqrt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:27.57513+00:00
-- url     : https://prove2.me/theorems/3a8f2392-f851-5c86-b672-58f54b43d127
-- title:
--   Ker Fc: exists rapid of norm sqrt
-- statement:
--   The Ker Fc construction uses the exists rapid of norm sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidFactorization.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidFactorization.lean#L50-L59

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

theorem GlobalTheory.CompanionTheory.KerFc.exists_rapid_of_norm_sqrt {h : C₀(ℝ, ℂ)} (hr : Rapid h) {k : ℝ → ℂ} (hc : Continuous k)
    (hn : ∀ y, ‖k y‖ = Real.sqrt ‖h y‖) : ∃ k' : C₀(ℝ, ℂ), (∀ y, k' y = k y) ∧ Rapid k' := by sorry
