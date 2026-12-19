-- Prove2me | solution 1 for ChoresWMMS.upper_tail_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:32:52.311687+00:00
-- url     : https://prove2.me/submissions/38604dc6-1583-4181-b264-44f0467cc760

import Theorems.hex_62.hex_25.Thm_ChoresWMMS_upper_tail_integral

open Finset MeasureTheory

theorem solution {M : Type} [Fintype M] (p : M → ℝ) (hp : ∀ h, 0 ≤ p h) :
    ∑ h, max (p h - 0) 0 = ∑ h, p h ∧
    (∀ z : ℝ, (∀ h, p h ≤ z) → ∑ h, max (p h - z) 0 = 0) ∧
    (∀ z : ℝ, ∑ h, max (p h - z) 0 =
      ∫ u in Set.Ioi z, ((univ.filter (fun h => u < p h)).card : ℝ)) := by
  have hE0 : ∀ z : ℝ, (∀ h, p h ≤ z) → ∑ h, max (p h - z) 0 = 0 := by
    intro z hz
    apply Finset.sum_eq_zero
    intro h _
    exact max_eq_right (by linarith [hz h])
  refine ⟨?_, hE0, ?_⟩
  · apply Finset.sum_congr rfl
    intro h _
    rw [sub_zero, max_eq_left (hp h)]
  · intro z
    set y : ℝ := |z| + ∑ h, |p h| with hy
    have hsum : ∀ h, |p h| ≤ ∑ h', |p h'| :=
      fun h => Finset.single_le_sum (f := fun h' => |p h'|) (fun _ _ => abs_nonneg _) (mem_univ h)
    have hzy : z ≤ y := by
      have := le_abs_self z
      have : 0 ≤ ∑ h, |p h| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    have hpy : ∀ h, p h ≤ y := by
      intro h
      have := le_abs_self (p h)
      have := hsum h
      have := abs_nonneg z
      linarith
    have hint := ChoresWMMS.upper_tail_integral p z y
    rw [hE0 y hpy, sub_zero] at hint
    rw [hint, intervalIntegral.integral_of_le hzy]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
    intro u hu
    have hu1 : z < u := hu.1
    have hu2 : ¬ (u ≤ y) := fun h => hu.2 ⟨hu1, h⟩
    push Not at hu2
    have : univ.filter (fun h => u < p h) = ∅ := by
      apply Finset.filter_false_of_mem
      intro h _
      have := hpy h
      linarith
    rw [this]
    simp
