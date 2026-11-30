-- Prove2me | Theorems.hex_47.hex_73.Thm_GlobalTheory_CompanionTheory_ArtinTower_imgSub_succ_le
-- name    : GlobalTheory.CompanionTheory.ArtinTower.imgSub_succ_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:55:00.166939+00:00
-- url     : https://prove2.me/theorems/4773b396-5b97-5273-9f34-f66ca773d91c
-- title:
--   Artin Tower: img Sub succ le
-- statement:
--   The Artin Tower construction uses the img Sub succ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinianLimitLiftOfCompatible.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinianLimitLiftOfCompatible.lean#L52-L64

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_93.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianLimitLiftOfCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArtinTower
universe w
variable {W : Type} [CommRing W] (S : Sys.{w} W) (N : ∀ n, Submodule W (S.M n))
  (y : ∀ n, S.M n)
variable {S N y}

theorem GlobalTheory.CompanionTheory.ArtinTower.imgSub_succ_le (hN : ∀ n x, x ∈ N (n + 1) → S.r n x ∈ N n) :
    ∀ k n, imgSub S N (k + 1) n ≤ imgSub S N k n := by sorry
