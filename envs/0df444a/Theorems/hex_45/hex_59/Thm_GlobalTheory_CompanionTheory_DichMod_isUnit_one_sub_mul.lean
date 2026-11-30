-- Prove2me | Theorems.hex_45.hex_59.Thm_GlobalTheory_CompanionTheory_DichMod_isUnit_one_sub_mul
-- name    : GlobalTheory.CompanionTheory.DichMod.isUnit_one_sub_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:27:38.855467+00:00
-- url     : https://prove2.me/theorems/4559ef62-3f80-5ae0-aa41-2cda8fb72398
-- title:
--   Dich Mod: is Unit one sub mul
-- statement:
--   The Dich Mod construction uses the is Unit one sub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DichotomyOfComparableModSquare.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DichotomyOfComparableModSquare.lean#L11-L15

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_a8.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityChainPowerFactorization
import Definitions.hex_79.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DichotomyOfComparableModSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DichMod
variable {S : Type} [CommRing S]

theorem GlobalTheory.CompanionTheory.DichMod.isUnit_one_sub_mul {ϖ : S} (hJ : ϖ ∈ (⊥ : Ideal S).jacobson) (w : S) :
    IsUnit (1 - w * ϖ) := by sorry
