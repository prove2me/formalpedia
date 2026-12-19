-- Prove2me | solution 1 for CVQKD.Gaussian.sector_sum_le_Bnk
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:17.555606+00:00
-- url     : https://prove2.me/submissions/d070e9e7-7ae4-4028-9a56-c2737f385182

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope
import Theorems.hex_cb.hex_e4.Thm_CVQKD_Gaussian_betaSurvival_mono
import Theorems.hex_38.hex_3a.Thm_CVQKD_Gaussian_betaSurvival_nonneg

noncomputable section

section
open scoped BigOperators
namespace CVQKD.Gaussian

private theorem denominator_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < ((n : ℝ) - 1) * ((n : ℝ) - 3) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

private theorem sectorWeight_nonneg {n : ℕ} (hn : 4 ≤ n) (j l : ℕ) :
    0 ≤ sectorWeight n j l := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  apply div_nonneg _ (denominator_pos hn).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (by linarith)) (by linarith)

/-- Every polynomial factor is bounded by its cutoff value. -/
private theorem sectorWeight_le_cutoff {n j l K : ℕ} (hn : 4 ≤ n)
    (hj : j ≤ K) (hl : l ≤ K) : sectorWeight n j l ≤ sectorWeight n K K := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hjR : (j : ℝ) ≤ K := by exact_mod_cast hj
  have hlR : (l : ℝ) ≤ K := by exact_mod_cast hl
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK1 : 0 ≤ (n : ℝ) + K - 1 := by linarith
  have hK2 : 0 ≤ (n : ℝ) + K - 2 := by linarith
  unfold sectorWeight
  apply div_le_div_of_nonneg_right _ (denominator_pos hn).le
  gcongr <;> first | positivity | linarith
end CVQKD.Gaussian
end

open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution {n k K : ℕ} (hn : 4 ≤ n) (hk : k ≤ K) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (∑ j ∈ Finset.range (k + 1), sectorWeight n j (k - j) * betaSurvival n j η) ≤
      Bnk n K * betaSurvival n K η := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      sectorWeight n j (k - j) * betaSurvival n j η ≤
        sectorWeight n K K * betaSurvival n K η := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjK : j ≤ K := hjk.trans hk
    exact mul_le_mul (sectorWeight_le_cutoff hn hjK ((Nat.sub_le k j).trans hk))
      (betaSurvival_mono hn hη0 hη1 hjK) (betaSurvival_nonneg hn j hη0 hη1)
      (sectorWeight_nonneg hn K K)
  calc
    (∑ j ∈ Finset.range (k + 1), sectorWeight n j (k - j) * betaSurvival n j η) ≤
        ∑ _j ∈ Finset.range (k + 1), sectorWeight n K K * betaSurvival n K η :=
      Finset.sum_le_sum hterm
    _ = (k + 1 : ℕ) * (sectorWeight n K K * betaSurvival n K η) := by simp
    _ ≤ (K + 1 : ℕ) * (sectorWeight n K K * betaSurvival n K η) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk 1)
        (mul_nonneg (sectorWeight_nonneg hn K K) (betaSurvival_nonneg hn K hη0 hη1))
    _ = Bnk n K * betaSurvival n K η := by
      unfold sectorWeight Bnk
      push_cast
      ring
