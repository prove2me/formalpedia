-- Prove2me | solution 1 for LatentRobust.boundaryRisk_lp_le_l2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:36:39.80565+00:00
-- url     : https://prove2.me/submissions/f760ff83-8dc9-4551-8339-e0ee078f6418

import Mathlib
import Definitions.hex_38.hex_4f.Def_LatentRobust_boundaryRisk

open LatentRobust

namespace LatentRobustAux

theorem norm_cmp {d : ℕ} (p : ℝ) (hp : 2 ≤ p) (v : Fin d → ℝ) :
    lpNorm 2 v ≤ (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * lpNorm p v := by
  unfold LatentRobust.lpNorm
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    simp
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  set A := ∑ i, |v i| ^ p with hA
  set B := ∑ i, |v i| ^ (2 : ℝ) with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have h1 : (B / d) ^ (p / 2) ≤ A / d := by
    have := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin d => (1 : ℝ) / d)
      (fun i => |v i| ^ (2 : ℝ)) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (show 1 ≤ p / 2 by linarith)
    have e1 : ∑ i : Fin d, (1 : ℝ) / d * |v i| ^ (2 : ℝ) = B / d := by
      rw [← Finset.mul_sum]; ring
    have e2 : ∑ i : Fin d, (1 : ℝ) / d * (|v i| ^ (2 : ℝ)) ^ (p / 2) = A / d := by
      rw [← Finset.mul_sum, hA]
      have : ∀ i, (|v i| ^ (2 : ℝ)) ^ (p / 2) = |v i| ^ p := fun i => by
        rw [← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring
      simp only [this]
      ring
    rw [e1, e2] at this
    exact this
  have hBd0 : 0 ≤ B / d := div_nonneg hB0 hdpos.le
  have h2 : B / d ≤ (A / d) ^ (2 / p) := by
    calc B / d = ((B / d) ^ (p / 2)) ^ (2 / p) := by
          rw [← Real.rpow_mul hBd0]
          have : p / 2 * (2 / p) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ (A / d) ^ (2 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hBd0 _) h1 (by positivity)
  have h3 : B ≤ d * (A / d) ^ (2 / p) := by
    have : B = d * (B / d) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 hdpos.le
  calc B ^ (1 / (2 : ℝ)) ≤ (d * (A / d) ^ (2 / p)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow hB0 h3 (by norm_num)
    _ = (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * A ^ (1 / p) := by
        rw [Real.mul_rpow hdpos.le (Real.rpow_nonneg (div_nonneg hA0 hdpos.le) _),
          ← Real.rpow_mul (div_nonneg hA0 hdpos.le),
          show 2 / p * (1 / (2 : ℝ)) = 1 / p by field_simp,
          Real.div_rpow hA0 hdpos.le, Real.rpow_sub hdpos]
        field_simp

end LatentRobustAux

open MeasureTheory in
theorem solution {d : ℕ} (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P] (p εp : ℝ)
    (hp : 2 ≤ p) (hεp : 0 ≤ εp) (h : (Fin d → ℝ) → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    boundaryRisk p εp P h ≤ boundaryRisk 2 (εp * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) P h := by
  unfold boundaryRisk adversarialRisk
  apply sub_le_sub_right
  apply ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
  apply MeasureTheory.measure_mono
  rintro xy ⟨x', hx', hneg⟩
  refine ⟨x', ?_, hneg⟩
  calc lpNorm 2 (x' - xy.1) ≤ (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * lpNorm p (x' - xy.1) :=
        LatentRobustAux.norm_cmp p hp _
    _ ≤ (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * εp :=
        mul_le_mul_of_nonneg_left hx' (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := mul_comm _ _
