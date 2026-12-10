-- Prove2me | solution 1 for EuclideanMeanWidthCore.euclidean_cs_and_triangle_any_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:56:05.393341+00:00
-- url     : https://prove2.me/submissions/8e45941f-b5b2-4fb5-b22f-49d3afdb69d7

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T
import Theorems.hex_99.hex_63.Thm_EuclideanMeanWidthCore_sumInt_add
import Theorems.hex_e2.hex_50.Thm_EuclideanMeanWidthCore_sumInt_congr
import Theorems.hex_42.hex_25.Thm_EuclideanMeanWidthCore_sumInt_mul_left
import Theorems.hex_57.hex_80.Thm_EuclideanMeanWidthCore_sumInt_nonneg
import Theorems.hex_68.hex_55.Thm_EuclideanMeanWidthCore_sumInt_sub
import Theorems.hex_68.hex_50.Thm_EuclideanMeanWidthCore_sumInt_swap

open EuclideanMeanWidthCore

theorem solution (d : Nat) (u v t : Fin d → Int) (c : Int) :
    (normSqD d (fun i => c * u i) = (c * c) * normSqD d u) ∧
    (normSqD d (fun i => (u i + t i) - (v i + t i)) = normSqD d (fun i => u i - v i)) ∧
    (dotD d u v * dotD d u v ≤ normSqD d u * normSqD d v) ∧
    (∀ ru rv : Int, 0 ≤ ru → 0 ≤ rv →
      normSqD d u ≤ ru * ru → normSqD d v ≤ rv * rv →
      normSqD d (fun i => u i + v i) ≤ (ru + rv) * (ru + rv)) := by
  have hscale : normSqD d (fun i => c * u i) = (c * c) * normSqD d u := by
    unfold normSqD dotD
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro i; grind
  have htrans : normSqD d (fun i => (u i + t i) - (v i + t i)) = normSqD d (fun i => u i - v i) := by
    unfold normSqD dotD
    apply sumInt_congr; intro i; grind
  have hcs : dotD d u v * dotD d u v ≤ normSqD d u * normSqD d v := by
    unfold normSqD dotD
    have hnn : 0 ≤ sumInt d (fun i => sumInt d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) := by
      apply sumInt_nonneg; intro i
      apply sumInt_nonneg; intro j
      by_cases h0 : 0 ≤ u i * v j - u j * v i
      · exact Int.mul_nonneg h0 h0
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hlag :
        sumInt d (fun i => sumInt d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
        2 * (sumInt d (fun i => u i * u i) * sumInt d (fun i => v i * v i) -
             sumInt d (fun i => u i * v i) * sumInt d (fun i => u i * v i)) := by
      have hexp :
          sumInt d (fun i => sumInt d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
          sumInt d (fun i => sumInt d (fun j =>
            ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) -
            2 * ((u i * v i) * (u j * v j)))) := by
        apply sumInt_congr; intro i; apply sumInt_congr; intro j; grind
      rw [hexp]
      have hsplit :
          sumInt d (fun i => sumInt d (fun j =>
            ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) -
            2 * ((u i * v i) * (u j * v j)))) =
          (sumInt d (fun i => sumInt d (fun j => (u i * u i) * (v j * v j))) +
           sumInt d (fun i => sumInt d (fun j => (u j * u j) * (v i * v i)))) -
          sumInt d (fun i => sumInt d (fun j => 2 * ((u i * v i) * (u j * v j)))) := by
        rw [← sumInt_add, ← sumInt_sub]
        apply sumInt_congr; intro i; rw [← sumInt_add, ← sumInt_sub]
      rw [hsplit]
      have ht1 : sumInt d (fun i => sumInt d (fun j => (u i * u i) * (v j * v j))) =
                 sumInt d (fun i => u i * u i) * sumInt d (fun j => v j * v j) := by
        have hi : sumInt d (fun i => sumInt d (fun j => (u i * u i) * (v j * v j))) =
                  sumInt d (fun i => (u i * u i) * sumInt d (fun j => v j * v j)) := by
          apply sumInt_congr; intro i; exact sumInt_mul_left d _ _
        rw [hi]
        have hc : sumInt d (fun i => (u i * u i) * sumInt d (fun j => v j * v j)) =
                  sumInt d (fun i => sumInt d (fun j => v j * v j) * (u i * u i)) := by
          apply sumInt_congr; intro i; exact Int.mul_comm _ _
        rw [hc, sumInt_mul_left, Int.mul_comm]
      have ht2 : sumInt d (fun i => sumInt d (fun j => (u j * u j) * (v i * v i))) =
                 sumInt d (fun i => u i * u i) * sumInt d (fun j => v j * v j) := by
        rw [sumInt_swap]; exact ht1
      have ht3 : sumInt d (fun i => sumInt d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
                 2 * (sumInt d (fun i => u i * v i) * sumInt d (fun j => u j * v j)) := by
        have h2l : sumInt d (fun i => sumInt d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
                   sumInt d (fun i => 2 * sumInt d (fun j => (u i * v i) * (u j * v j))) := by
          apply sumInt_congr; intro i; exact sumInt_mul_left d 2 _
        rw [h2l, sumInt_mul_left]
        apply congrArg (2 * ·)
        have hi : sumInt d (fun i => sumInt d (fun j => (u i * v i) * (u j * v j))) =
                  sumInt d (fun i => (u i * v i) * sumInt d (fun j => u j * v j)) := by
          apply sumInt_congr; intro i; exact sumInt_mul_left d _ _
        rw [hi]
        have hc : sumInt d (fun i => (u i * v i) * sumInt d (fun j => u j * v j)) =
                  sumInt d (fun i => sumInt d (fun j => u j * v j) * (u i * v i)) := by
          apply sumInt_congr; intro i; exact Int.mul_comm _ _
        rw [hc, sumInt_mul_left, Int.mul_comm]
      rw [ht1, ht2, ht3]; omega
    omega
  refine ⟨hscale, htrans, hcs, ?_⟩
  intro ru rv hru hrv hu_le hv_le
  have hexp_sum : normSqD d (fun i => u i + v i) = normSqD d u + 2 * dotD d u v + normSqD d v := by
    unfold normSqD dotD
    have h1 : sumInt d (fun i => (u i + v i) * (u i + v i)) =
              sumInt d (fun i => (u i * u i + 2 * (u i * v i)) + v i * v i) := by
      apply sumInt_congr; intro i; grind
    rw [h1, sumInt_add, sumInt_add, sumInt_mul_left]
  have hnu_nn : 0 ≤ normSqD d u := by
    unfold normSqD dotD; apply sumInt_nonneg; intro i
    by_cases h0 : 0 ≤ u i
    · exact Int.mul_nonneg h0 h0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hnv_nn : 0 ≤ normSqD d v := by
    unfold normSqD dotD; apply sumInt_nonneg; intro i
    by_cases h0 : 0 ≤ v i
    · exact Int.mul_nonneg h0 h0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hdot_le : dotD d u v ≤ ru * rv := by
    by_cases hle : dotD d u v ≤ 0
    · have : 0 ≤ ru * rv := Int.mul_nonneg hru hrv; omega
    · have hprod_le : normSqD d u * normSqD d v ≤ (ru * ru) * (rv * rv) := by
        have h1 : normSqD d u * normSqD d v ≤ (ru * ru) * normSqD d v :=
          Int.mul_le_mul_of_nonneg_right hu_le hnv_nn
        have h2 : (ru * ru) * normSqD d v ≤ (ru * ru) * (rv * rv) :=
          Int.mul_le_mul_of_nonneg_left hv_le (Int.mul_nonneg hru hru)
        omega
      have hsq : dotD d u v * dotD d u v ≤ (ru * rv) * (ru * rv) := by grind
      by_cases hgt : ru * rv < dotD d u v
      · have : (ru * rv) * (ru * rv) < dotD d u v * dotD d u v := by
          have hr_nn : 0 ≤ ru * rv := Int.mul_nonneg hru hrv
          have hstep1 : (ru * rv) * (ru * rv) ≤ (ru * rv) * dotD d u v :=
            Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hr_nn
          have hstep2 : (ru * rv) * dotD d u v < dotD d u v * dotD d u v := by
            have hdiff : 0 < (dotD d u v - ru * rv) * dotD d u v :=
              Int.mul_pos (by omega) (by omega)
            grind
          omega
        omega
      · omega
  rw [hexp_sum]
  grind
