-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.conditioned_occupation_forces_unbounded_range
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:46:54.238283+00:00
-- url     : https://prove2.me/submissions/a923e2d1-1596-4ffc-a1af-ba69fdb19df7

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv
import Theorems.hex_e1.hex_e1.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_occupation_bounded_window_finite
import Theorems.hex_fb.hex_b2.Thm_Kyprianou_Ch10_Exercise102Repair_finite_occupation_rules_out_confinement

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

open scoped NNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z : ℝ → Ω → ℝ) (W : ℝ≥0 → ℝ) (hW : Continuous W) (hWn : ∀ a, 0 ≤ W a)
    (x : ℝ) (hx : 0 < x)
    (hNonneg : ∀ᵐ w ∂Q, ∀ t : ℝ, 0 ≤ t → 0 ≤ Z t w)
    (hOcc : ∀ b : ℝ, 0 ≤ b →
       (∫⁻ t in Ici (0 : ℝ), Q {w | Z t w ∈ Icc (0 : ℝ) b}) =
        ∫⁻ y in Icc (0 : ℝ) b, ENNReal.ofReal ((y/x) *
         (W (Real.toNNReal y) - (if y < x then 0 else W (Real.toNNReal (y-x)))))) :
    ∀ᵐ w ∂Q, ∀ b : ℝ, ∃ t : ℝ, 0 ≤ t ∧ b < Z t w := by
  have hN (n : ℕ) : ∀ᵐ w ∂Q, ∃ t : ℝ, 0 ≤ t ∧ (n : ℝ) < Z t w := by
    rw [ae_iff]
    have hF : (∫⁻ t in Ici (0 : ℝ), Q {w | Z t w ∈ Icc (0 : ℝ) (n : ℝ)}) < ⊤ := by
      rw [hOcc _ (Nat.cast_nonneg n)]
      exact Kyprianou.Ch10.Exercise102Repair.conditioned_occupation_bounded_window_finite W hW hWn x n hx (Nat.cast_nonneg n)
    have hC := Kyprianou.Ch10.Exercise102Repair.finite_occupation_rules_out_confinement Q Z (Icc (0 : ℝ) (n : ℝ)) hF
    refine le_antisymm ?_ bot_le
    rw [← hC]
    apply measure_mono_ae
    filter_upwards [hNonneg] with w hw hA t ht
    exact ⟨hw t ht, le_of_not_gt (fun h => hA ⟨t,ht,h⟩)⟩
  filter_upwards [ae_all_iff.2 hN] with w hw b
  obtain ⟨n,hn⟩ := exists_nat_ge b
  obtain ⟨t,ht,h⟩ := hw n
  exact ⟨t,ht,hn.trans_lt h⟩
