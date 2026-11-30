-- Prove2me | Theorems.hex_00.hex_0c.Thm_GlobalTheory_CompanionTheory_ValIntClosed_exists_eq_of_isIntegral
-- name    : GlobalTheory.CompanionTheory.ValIntClosed.exists_eq_of_isIntegral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:08.872231+00:00
-- url     : https://prove2.me/theorems/000c14f0-422c-55eb-9b46-8f28f8a72ecf
-- title:
--   Val Int Closed: exists eq of is Integral
-- statement:
--   The Val Int Closed construction uses the exists eq of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralLocalizationAwayInRing.lean#L8-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralLocalizationAwayInRing.lean#L8-L80

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ValIntClosed

theorem GlobalTheory.CompanionTheory.ValIntClosed.exists_eq_of_isIntegral : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ nonZeroDivisors S → Val ϖ →
    ∀ x : Localization.Away ϖ, IsIntegral S x → ∃ y : S, algebraMap S (Localization.Away ϖ) y = x := by sorry
