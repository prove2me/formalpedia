-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Cmp.iD_mul_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:29:23.21821+00:00
-- url     : https://prove2.me/submissions/2009392f-7968-4aba-b966-13ebe631f06e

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
theorem _root_.solution {k : Type} [Field k] {n : ℕ} (g x : GL (Ix n) k) (hx : x.1.toBlocks₁₂ = 0) :
    iD (g * x) = iD g := by
  have hd : dBlk (g * x) = dBlk g * x.1.toBlocks₂₂ := by
    have e : (g * x).1 = fromBlocks g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂ *
        fromBlocks x.1.toBlocks₁₁ x.1.toBlocks₁₂ x.1.toBlocks₂₁ x.1.toBlocks₂₂ := by
      simp [fromBlocks_toBlocks]
    unfold dBlk
    rw [e, fromBlocks_multiply, toBlocks_fromBlocks₂₂, hx]
    simp
  have hu : IsUnit x.1.toBlocks₂₂.det := by
    have h0 : x.1 = fromBlocks x.1.toBlocks₁₁ 0 x.1.toBlocks₂₁ x.1.toBlocks₂₂ := by
      rw [← hx, fromBlocks_toBlocks]
    have hd : IsUnit x.1.det := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit
    rw [h0, det_fromBlocks_zero₁₂] at hd
    exact isUnit_of_mul_isUnit_right hd
  unfold iD
  rw [hd, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu]
end GlobalTheory.CompanionTheory.Jp.Cmp
