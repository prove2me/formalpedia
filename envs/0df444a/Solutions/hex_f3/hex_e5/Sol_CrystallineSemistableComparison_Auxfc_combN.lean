-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfc.combN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:01:18.820262+00:00
-- url     : https://prove2.me/submissions/20b05f65-1b00-45cd-ad41-3f8a6aef6f4a

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
open GlobalTheory.CatH (face toLast)
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfc
open Finset
namespace CrystallineSemistableComparison.Auxfc
theorem _root_.solution {M : Type*} [AddCommGroup M] (n : ℕ) (Q : ℕ → ℕ → M) (hQ : ∀ i < n+1, Q i (i+1) = Q (i+1) (i+1)) :
    ∑ j ∈ range (n+2), ∑ i ∈ range (n+1), (-1:ℤ)^(j+i) • (if j ≤ i then Q (i+1) j else Q i (j+1)) +
      ∑ i ∈ range (n+2), ∑ k ∈ range (n+3), (-1:ℤ)^(i+k) • Q i k = Q 0 0 - Q (n+1) (n+2) := by
  have h1 : ∑ j ∈ range (n+2), ∑ i ∈ range (n+1), (-1:ℤ)^(j+i) • (if j ≤ i then Q (i+1) j else Q i (j+1)) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (i+1), (-1:ℤ)^(j+i) • Q (i+1) j +
      ∑ i ∈ range (n+1), ∑ j ∈ Ico (i+1) (n+2), (-1:ℤ)^(j+i) • Q i (j+1) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ n + 2 := by simp at hi; omega
    rw [← Finset.sum_range_add_sum_Ico _ hi']
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp at hj; rw [if_pos (by omega)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp at hj; rw [if_neg (by omega)]
  have h2 : ∑ i ∈ range (n+2), ∑ k ∈ range (n+3), (-1:ℤ)^(i+k) • Q i k =
      ∑ i ∈ range (n+2), ∑ k ∈ range i, (-1:ℤ)^(i+k) • Q i k + ∑ i ∈ range (n+2), (Q i i - Q i (i+1)) +
      ∑ i ∈ range (n+2), ∑ k ∈ Ico (i+2) (n+3), (-1:ℤ)^(i+k) • Q i k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    rw [← Finset.sum_range_add_sum_Ico _ (show i ≤ n+3 by omega), Finset.sum_eq_sum_Ico_succ_bot (show i < n+3 by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show i+1 < n+3 by omega)]
    have e1 : (-1:ℤ)^(i+i) = 1 := by rw [← two_mul, pow_mul]; simp
    have e2 : (-1:ℤ)^(i+(i+1)) = -1 := by rw [← add_assoc, pow_succ, ← two_mul, pow_mul]; simp
    rw [e1, e2, one_smul, neg_one_smul, show i + 1 + 1 = i + 2 by omega]; abel
  have h3 : ∑ i ∈ range (n+2), ∑ k ∈ range i, (-1:ℤ)^(i+k) • Q i k = -∑ i ∈ range (n+1), ∑ j ∈ range (i+1), (-1:ℤ)^(j+i) • Q (i+1) j := by
    rw [Finset.sum_range_succ', Finset.sum_range_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i + 1 + j = (j + i) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
  have h4 : ∑ i ∈ range (n+2), ∑ k ∈ Ico (i+2) (n+3), (-1:ℤ)^(i+k) • Q i k = -∑ i ∈ range (n+1), ∑ j ∈ Ico (i+1) (n+2), (-1:ℤ)^(j+i) • Q i (j+1) := by
    rw [Finset.sum_range_succ, show n + 1 + 2 = n + 3 by omega, Finset.Ico_self, Finset.sum_empty, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_Ico_add' (fun k => (-1:ℤ)^(i+k) • Q i k) (i+1) (n+2) 1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i + (j + 1) = (j + i) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
  have h5 : ∑ i ∈ range (n+2), (Q i i - Q i (i+1)) = Q 0 0 - Q (n+1) (n+2) := by
    rw [Finset.sum_range_succ]
    have : ∑ i ∈ range (n+1), (Q i i - Q i (i+1)) = ∑ i ∈ range (n+1), (Q i i - Q (i+1) (i+1)) :=
      Finset.sum_congr rfl fun i hi => by simp at hi; rw [hQ i (by omega)]
    rw [this, Finset.sum_range_sub' (fun i => Q i i)]; abel
  rw [h1, h2, h3, h4, h5]; abel
end CrystallineSemistableComparison.Auxfc
