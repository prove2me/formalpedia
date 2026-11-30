-- Prove2me | Theorems.hex_00.hex_8d.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_wtDual_iSupIndep
-- name    : GlobalTheory.CompanionTheory.RealCount.Tope.wtDual_iSupIndep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:05:28.413274+00:00
-- url     : https://prove2.me/theorems/008d672d-7ce2-5b78-82c9-0a643b81cc6a
-- title:
--   Tope: wt Dual i Sup Indep
-- statement:
--   The Tope construction uses the wt Dual i Sup Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorCharInjective.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorCharInjective.lean#L87-L92

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_d8.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorCharInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.Tope.wtDual_iSupIndep : ∀ {n : ℕ} (E : KMod n), iSupIndep (wtDual E) := by sorry
