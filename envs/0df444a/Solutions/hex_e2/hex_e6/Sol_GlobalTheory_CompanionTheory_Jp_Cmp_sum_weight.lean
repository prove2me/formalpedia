-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Cmp.sum_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:30:28.027135+00:00
-- url     : https://prove2.me/submissions/97f3b42a-b04b-453a-b5a0-da765c9ead27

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
import Theorems.hex_09.hex_2d.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_sum_fib
import Theorems.hex_c2.hex_df.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_count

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
theorem _root_.solution {k : Type} [Field k] [Fintype k] (n : ℕ) (f : ℕ → ℂ) :
    sumG (fun g : GL (Ix n) k => (Fintype.card k : ℂ) ^ (2 * n * iD g) * f (iD g)) =
      (Fintype.card k : ℂ) ^ (n * n) * sumG (fun h : GL (Ix n) k => f (lowerLeftBlock h).rank) := by
  classical
  haveI := Fintype.ofFinite (GL (Ix n) k)
  unfold sumG
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have a := sum_fib (iD (k := k) (n := n)) n (fun g => by unfold iD; omega)
    (fun i => (Fintype.card k : ℂ) ^ (2 * n * i) * f i)
  have b := sum_fib (fun h : GL (Ix n) k => (lowerLeftBlock h).rank) n
    (fun g => by simpa using (lowerLeftBlock g).rank_le_card_width) f
  rw [a, b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have c := count (k := k) n i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have c' := congrArg (Nat.cast : ℕ → ℂ) c
  push_cast at c'
  linear_combination (f i) * c'
end GlobalTheory.CompanionTheory.Jp.Cmp
