-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_inverse_square_penalty_factor_three_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:46:41.422732+00:00
-- url     : https://prove2.me/submissions/e00130ec-da77-42a9-9acb-d68347806117

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_c0.hex_13.Thm_FoundationsML_ModelSelection_srm_prior_weighted_factor_three_oracle

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (h : ℕ → X → Y) (hA : ∀ k, MeasurableSet {x | h k x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → ℕ) (hsel1 : ∀ S, 1 ≤ sel S)
    (hopt : ∀ S k, 1 ≤ k →
      EmpiricalError S c (h (sel S)) + Real.log (Real.pi ^ 2 * (sel S : ℝ) ^ 2 / 6) / m ≤
        EmpiricalError S c (h k) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / m)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ k : ℕ, 1 ≤ k → GeneralizationError D c (h (sel S)) ≤
          3 * GeneralizationError D c (h k) +
            6 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / (3 * δ)) / m}).toReal := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set w : ℕ → ℝ := fun n => 6 / Real.pi ^ 2 * (1 / (n : ℝ) ^ 2) with hw
  have hHas : HasSum w 1 := by
    have := hasSum_zeta_two.mul_left (6 / Real.pi ^ 2)
    have e : 6 / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = 1 := by field_simp
    rw [e] at this
    exact this
  have hw0 : ∀ n, 0 ≤ w n := fun n => by simp only [hw]; positivity
  have hwpos : ∀ n, 0 < w n → 1 ≤ n := by
    intro n hn
    by_contra hc
    have : n = 0 := by omega
    subst this
    simp [hw] at hn
  have hwpos' : ∀ n, 1 ≤ n → 0 < w n := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hw]; positivity
  have hlog : ∀ n, 1 ≤ n → Real.log (1 / w n) = Real.log (Real.pi ^ 2 * (n : ℝ) ^ 2 / 6) := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1
    simp only [hw]
    field_simp
  have hlog2 : ∀ n, 1 ≤ n →
      Real.log (2 / (w n * δ)) = Real.log (Real.pi ^ 2 * (n : ℝ) ^ 2 / (3 * δ)) := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    congr 1
    simp only [hw]
    field_simp
    ring
  have hopt' : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel S)) + Real.log (1 / w (sel S)) / m ≤
        EmpiricalError S c (h i) + Real.log (1 / w i) / m := by
    intro S i hi
    rw [hlog _ (hsel1 S), hlog _ (hwpos i hi)]
    exact hopt S i (hwpos i hi)
  have key := srm_prior_weighted_factor_three_oracle D c h hA w hw0 hHas.summable
    (le_of_eq hHas.tsum_eq) m hm sel (fun S => hwpos' _ (hsel1 S)) hopt' δ hδ0
  refine key.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS
  simp only [Set.mem_setOf_eq] at hS ⊢
  intro k hk
  have := hS k (hwpos' k hk)
  rwa [hlog2 k hk] at this
