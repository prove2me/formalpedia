-- Prove2me | solution 1 for Kyprianou.Ch05.polarTranslatedIntervalPackingV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:47:21.417167+00:00
-- url     : https://prove2.me/submissions/7aa3c631-3c33-4ba1-b5a2-c5b08889b167

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem solution (U : Measure ℝ) [IsFiniteMeasure U] (h : ℝ → ℝ) (c r : ℝ)
    (hr : r ≠ 0) (hc : 0 < c)
    (hbound : ∀ x : ℝ,
      h x * (U (Ioo (-|r|/4) (|r|/4))).toReal ≤
        (U (Ioo (x-|r|/4) (x+|r|/4))).toReal)
    (n : ℕ) (hn : ∀ j : ℕ, j < n → c ≤ h ((j : ℝ)*r)) :
    (n : ℝ)*(c*(U (Ioo (-|r|/4) (|r|/4))).toReal) ≤ (U univ).toReal := by
  -- the interval radius is positive
  have hr0 : 0 < |r| := abs_pos.mpr hr
  have hc0 : (0:ℝ) ≤ c := hc.le
  -- each of the `n` intervals carries at least `c * m`
  have hsingle : ∀ j : ℕ, j < n →
      c * (U (Ioo (-|r|/4) (|r|/4))).toReal ≤
        (U (Ioo ((j:ℝ)*r - |r|/4) ((j:ℝ)*r + |r|/4))).toReal := by
    intro j hj
    exact le_trans (mul_le_mul_of_nonneg_right (hn j hj) ENNReal.toReal_nonneg)
      (hbound ((j:ℝ)*r))
  -- the intervals are pairwise disjoint (centres at distance `≥ |r| = 4 * (|r|/4)`)
  have hdisj : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n, j ≠ k →
      Disjoint (Ioo ((j:ℝ)*r - |r|/4) ((j:ℝ)*r + |r|/4))
        (Ioo ((k:ℝ)*r - |r|/4) ((k:ℝ)*r + |r|/4)) := by
    intro j _ k _ hjk
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [Set.mem_Ioo] at hz hz'
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨hz1', hz2'⟩ := hz'
    have hjk' : (j:ℝ) ≠ (k:ℝ) := by exact_mod_cast hjk
    have hdiff : (1:ℝ) ≤ |(j:ℝ) - (k:ℝ)| := by
      rcases lt_or_gt_of_ne hjk' with hlt | hgt
      · have hk : (j:ℝ) + 1 ≤ (k:ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hlt)
        rw [abs_of_neg (by linarith)]
        linarith
      · have hk : (k:ℝ) + 1 ≤ (j:ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hgt)
        rw [abs_of_pos (by linarith)]
        linarith
    have hfar : 2 * (|r|/4) ≤ |(j:ℝ)*r - (k:ℝ)*r| := by
      rw [← sub_mul, abs_mul]
      have h1 : (1:ℝ) * |r| ≤ |(j:ℝ) - (k:ℝ)| * |r| :=
        mul_le_mul_of_nonneg_right hdiff (abs_nonneg r)
      calc 2 * (|r|/4) = |r|/2 := by ring
        _ ≤ 1 * |r| := by rw [one_mul]; exact (half_lt_self hr0).le
        _ ≤ |(j:ℝ) - (k:ℝ)| * |r| := h1
    have hxz : |(j:ℝ)*r - z| < |r|/4 := by
      rw [abs_lt]
      constructor <;> linarith
    have hkz : |(k:ℝ)*r - z| < |r|/4 := by
      rw [abs_lt]
      constructor <;> linarith
    have hsub : (j:ℝ)*r - (k:ℝ)*r = ((j:ℝ)*r - z) + (z - (k:ℝ)*r) := by ring
    have hle : |(j:ℝ)*r - (k:ℝ)*r| < 2 * (|r|/4) := by
      calc |(j:ℝ)*r - (k:ℝ)*r| = |((j:ℝ)*r - z) + (z - (k:ℝ)*r)| := by rw [hsub]
        _ ≤ |(j:ℝ)*r - z| + |z - (k:ℝ)*r| := abs_add_le _ _
        _ = |(j:ℝ)*r - z| + |(k:ℝ)*r - z| := by rw [abs_sub_comm z]
        _ < |r|/4 + |r|/4 := add_lt_add hxz hkz
        _ = 2 * (|r|/4) := by ring
    linarith
  -- the union of the `n` intervals has measure the sum of the measures
  have hunion : U (⋃ j ∈ Finset.range n, Ioo ((j:ℝ)*r - |r|/4) ((j:ℝ)*r + |r|/4))
      = ∑ j ∈ Finset.range n, U (Ioo ((j:ℝ)*r - |r|/4) ((j:ℝ)*r + |r|/4)) :=
    measure_biUnion_finset hdisj (fun j _ => isOpen_Ioo.measurableSet)
  have hsum : ∑ j ∈ Finset.range n, c * (U (Ioo (-|r|/4) (|r|/4))).toReal
      = (n : ℝ) * (c * (U (Ioo (-|r|/4) (|r|/4))).toReal) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (n : ℝ) * (c * (U (Ioo (-|r|/4) (|r|/4))).toReal)
      = ∑ j ∈ Finset.range n, c * (U (Ioo (-|r|/4) (|r|/4))).toReal := hsum.symm
    _ ≤ ∑ j ∈ Finset.range n,
          (U (Ioo ((j:ℝ)*r - |r|/4) ((j:ℝ)*r + |r|/4))).toReal :=
        Finset.sum_le_sum fun j hj => hsingle j (Finset.mem_range.1 hj)
    _ = (∑ j ∈ Finset.range n,
          U (Ioo ((j:ℝ)*r - |r|/4) ((j:ℝ)*r + |r|/4))).toReal := by
        rw [ENNReal.toReal_sum (fun j _ => measure_ne_top U _)]
    _ = (U (⋃ j ∈ Finset.range n,
          Ioo ((j:ℝ)*r - |r|/4) ((j:ℝ)*r + |r|/4))).toReal := by
        rw [hunion]
    _ ≤ (U univ).toReal := by
        refine ENNReal.toReal_mono (measure_ne_top U univ) ?_
        exact measure_mono
          (Set.iUnion_subset fun j => Set.iUnion_subset fun _ => Set.subset_univ _)
