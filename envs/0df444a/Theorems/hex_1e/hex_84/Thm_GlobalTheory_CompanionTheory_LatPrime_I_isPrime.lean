-- Prove2me | Theorems.hex_1e.hex_84.Thm_GlobalTheory_CompanionTheory_LatPrime_I_isPrime
-- name    : GlobalTheory.CompanionTheory.LatPrime.I_isPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:40.669547+00:00
-- url     : https://prove2.me/theorems/1e843b5a-135f-5e21-a5f7-249d200457cd
-- title:
--   Lat Prime: I is Prime
-- statement:
--   The Lat Prime construction uses the I is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIdealIsPrime.lean#L74-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIdealIsPrime.lean#L74-L117

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_76.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIdealIsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPrime

theorem GlobalTheory.CompanionTheory.LatPrime.I_isPrime : ∀ {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W)
    (l M : ℕ) (m : ℕ), Lat.Hyp f ξ l m → (Lat.I f ξ l M).IsPrime := by sorry
