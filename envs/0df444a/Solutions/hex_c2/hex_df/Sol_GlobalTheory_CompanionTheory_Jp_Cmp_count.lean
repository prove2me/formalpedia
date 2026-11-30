-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Cmp.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:20:16.133541+00:00
-- url     : https://prove2.me/submissions/04b2041a-2032-4b5f-9f01-b2720dc6d8f5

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
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_cnt_swap
import Theorems.hex_e9.hex_68.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_cnt_rank
import Theorems.hex_5b.hex_31.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_card_by_rank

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
theorem _root_.solution {k : Type} [Field k] [Fintype k] (n i : ℕ) (hi : i ≤ n) :
    Nat.card {g : GL (Ix n) k // iD g = i} * Fintype.card k ^ (2 * n * i) =
      Nat.card {g : GL (Ix n) k // (lowerLeftBlock g).rank = i} * Fintype.card k ^ (n * n) := by
  have h1 : Nat.card {g : GL (Ix n) k // iD g = i} = Nat.card {g : GL (Ix n) k // (dBlk g).rank = n - i} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
    have : (dBlk g).rank ≤ n := by simpa using (dBlk g).rank_le_card_width
    unfold iD
    omega
  rw [h1, cnt_swap, card_by_rank, card_by_rank]
  have hr := cnt_rank k n i hi
  have e1 : n - (n - i) = i := by omega
  rw [e1]
  have e2 : n * (n - i) + 2 * n * i = n * i + n * n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [Nat.add_sub_cancel_left]
    ring
  set c := Nat.card {g : GL (Ix n) k // lowerLeftBlock g = 0 ∧ dBlk g = 1}
  set q := Fintype.card k
  set Ia := ∏ j ∈ Finset.range (n - i), (q ^ n - q ^ j)
  set Ib := ∏ j ∈ Finset.range i, (q ^ n - q ^ j)
  set Ra := Nat.card {D : Matrix (Fin n) (Fin n) k // D.rank = i}
  set Rb := Nat.card {D : Matrix (Fin n) (Fin n) k // D.rank = n - i}
  calc Rb * (c * (q ^ (n * (n - i)) * Ib)) * q ^ (2 * n * i)
      = (Rb * Ib) * c * q ^ (n * (n - i) + 2 * n * i) := by rw [pow_add]; ring
    _ = (Ra * Ia) * c * q ^ (n * i + n * n) := by rw [hr, e2]
    _ = Ra * (c * (q ^ (n * i) * Ia)) * q ^ (n * n) := by rw [pow_add]; ring
end GlobalTheory.CompanionTheory.Jp.Cmp
