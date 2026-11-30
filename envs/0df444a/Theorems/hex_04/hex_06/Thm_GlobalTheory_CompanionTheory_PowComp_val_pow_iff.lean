-- Prove2me | Theorems.hex_04.hex_06.Thm_GlobalTheory_CompanionTheory_PowComp_val_pow_iff
-- name    : GlobalTheory.CompanionTheory.PowComp.val_pow_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:24:46.454939+00:00
-- url     : https://prove2.me/theorems/04064fb5-561c-598f-8f33-cd05e88f8743
-- title:
--   Pow Comp: val pow iff
-- statement:
--   The Pow Comp construction uses the val pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationPowerIff.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationPowerIff.lean#L12-L29

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_91.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationPowerIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowComp

theorem GlobalTheory.CompanionTheory.PowComp.val_pow_iff {S : Type} [CommRing S] (ϖ : S) (k : ℕ) (hk : k ≠ 0) : Val (ϖ ^ k) ↔ Val ϖ := by sorry
