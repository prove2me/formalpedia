-- Prove2me | Theorems.hex_2e.hex_b1.Thm_GlobalTheory_CompanionTheory_AicLimit_aic_of_step
-- name    : GlobalTheory.CompanionTheory.AicLimit.aic_of_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:23.02213+00:00
-- url     : https://prove2.me/theorems/2eb16c0e-cdd7-5d84-bf3e-06ea124186e5
-- title:
--   Aic Limit: aic of step
-- statement:
--   The Aic Limit construction uses the aic of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyIntegrallyClosedOfNewton.lean#L49-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyIntegrallyClosedOfNewton.lean#L49-L96

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_b6.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyIntegrallyClosedOfNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AicLimit

theorem GlobalTheory.CompanionTheory.AicLimit.aic_of_step : ∀ {S : Type} [CommRing S] (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S],
    Step ϖ → (∀ (z : S) (m d : ℕ), 0 < d → ϖ ^ (m * d) ∣ z ^ d → ϖ ^ m ∣ z) → Aic S := by sorry
