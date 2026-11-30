-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Cmp.red_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:23:05.882913+00:00
-- url     : https://prove2.me/submissions/f54e11db-4f60-47d4-bb5a-8dd39ac20313

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
import Definitions.hex_a9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionUniqueUpToParabolicStatement
import Definitions.hex_72.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSquareCongruenceConjugationStatement
import Definitions.hex_d7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueUpperUnipotentLiftStatement
import Definitions.hex_95.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCorankEqRankLowerLeftStatement
import Definitions.hex_bf.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorankStatement
import Definitions.hex_6f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidueStatement
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageInvariantRightTranslationStatement
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankLowerLeftEqLowerRightStatement
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFixedLowerRightBlockStatement
import Definitions.hex_3c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCompletionsToFullRankStatement
import Definitions.hex_80.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankCompletionSymmetryStatement
import Definitions.hex_2e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactnessStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Cmp
namespace GlobalTheory.CompanionTheory.Jp.Cmp
theorem _root_.solution {O L : Type} [CommRing O] [IsLocalRing O] [Field L] [Algebra O L] {n : ℕ} {w : Lˣ}
    {κ j j' : GL (Ix n) O} {h : GL (Ix n) (IsLocalRing.ResidueField O)} (hr : IsRed (O := O) w κ h)
    (e : inL j * tauM w = tauM w * inL j') : IsRed (O := O) w (κ * j) (h * resK j') := by
  obtain ⟨a, d, b, κ', E, R⟩ := hr
  refine ⟨a, d, b, κ' * j', ?_, ?_⟩
  · rw [map_mul, mul_assoc, e, ← mul_assoc, E, map_mul, mul_assoc]
  · rw [map_mul, R]
end GlobalTheory.CompanionTheory.Jp.Cmp
