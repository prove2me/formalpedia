-- Prove2me | solution 1 for MonteCarloBound.LowerBound.theorem2_loo_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:54.317519+00:00
-- url     : https://prove2.me/submissions/7686605f-525e-4fc7-be24-6df2dbc62f3a

import Mathlib
import Definitions.hex_8c.hex_f5.Def_SolutionQuality_SRP_Setting
import Definitions.hex_e3.hex_6c.Def_MonteCarloBound_LowerBound_Setting

open MeasureTheory ProbabilityTheory SolutionQuality.SRP MonteCarloBound.LowerBound

theorem solution {d : ℕ} {Ξ : Type*}
    (f : E d → Ξ → ℝ) (X : Set (E d)) (hX : X.Nonempty)
    (s : ℕ → Ξ) (n : ℕ) (hn : 1 ≤ n)
    (hbdd : ∀ i ≤ n,
      BddBelow ((fun x => sampleMean f (fun j => s (skipIndex i j)) n x) '' X)) :
    (1 / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), looValue f X s n i ≤
      saaValue f X s (n + 1) := by
  classical
  have hskip (i : ℕ) : Function.Injective (skipIndex i) := by
    intro a b hab
    by_cases ha : a < i <;> by_cases hb : b < i <;>
      simp [skipIndex, ha, hb] at hab <;> omega
  have hsum (i : ℕ) (hi : i ≤ n) (a : ℕ → ℝ) :
      ∑ j ∈ Finset.range n, a (skipIndex i j) =
        (∑ j ∈ Finset.range (n + 1), a j) - a i := by
    calc
      ∑ j ∈ Finset.range n, a (skipIndex i j) =
          ∑ j ∈ (Finset.range (n + 1)).erase i, a j := by
        apply Finset.sum_bij (fun j _ => skipIndex i j)
        · intro j hj
          have hjn : j < n := Finset.mem_range.mp hj
          apply Finset.mem_erase.mpr
          constructor
          · simp only [skipIndex]
            split_ifs <;> omega
          · apply Finset.mem_range.mpr
            simp only [skipIndex]
            split_ifs <;> omega
        · intro a _ b _ hab
          exact hskip i hab
        · intro b hb
          rcases Finset.mem_erase.mp hb with ⟨hbi, hbn⟩
          have hbn' : b < n + 1 := Finset.mem_range.mp hbn
          by_cases hlt : b < i
          · refine ⟨b, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [skipIndex, if_pos hlt]
          · refine ⟨b - 1, Finset.mem_range.mpr (by omega), ?_⟩
            have hnot : ¬b - 1 < i := by omega
            simp only [skipIndex, if_neg hnot]
            omega
        · intro j _
          rfl
      _ = (∑ j ∈ Finset.range (n + 1), a j) - a i :=
        Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have havg (x : E d) :
      (1 / ((n : ℝ) + 1)) *
          ∑ i ∈ Finset.range (n + 1),
            sampleMean f (fun j => s (skipIndex i j)) n x =
        sampleMean f s (n + 1) x := by
    have hsummean :
        (∑ i ∈ Finset.range (n + 1),
          sampleMean f (fun j => s (skipIndex i j)) n x) =
          (1 / (n : ℝ)) *
            (((n : ℝ) + 1) * (∑ j ∈ Finset.range (n + 1), f x (s j)) -
              (∑ j ∈ Finset.range (n + 1), f x (s j))) := by
      calc
        (∑ i ∈ Finset.range (n + 1),
            sampleMean f (fun j => s (skipIndex i j)) n x) =
            ∑ i ∈ Finset.range (n + 1),
              (1 / (n : ℝ)) *
                ((∑ j ∈ Finset.range (n + 1), f x (s j)) - f x (s i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [sampleMean,
            hsum i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (fun j => f x (s j))]
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
    rw [hsummean]
    simp only [sampleMean, Nat.cast_add, Nat.cast_one]
    field_simp [hn0, hn1]
    <;> ring
  apply le_csInf (hX.image (fun x => sampleMean f s (n + 1) x))
  rintro _ ⟨x, hx, rfl⟩
  calc
    (1 / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), looValue f X s n i ≤
        (1 / ((n : ℝ) + 1)) *
          ∑ i ∈ Finset.range (n + 1),
            sampleMean f (fun j => s (skipIndex i j)) n x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i hi
      exact csInf_le (hbdd i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) ⟨x, hx, rfl⟩
    _ = sampleMean f s (n + 1) x := havg x
