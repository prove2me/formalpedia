-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave4_04a_bv_actual_interval_intrinsic_negative_jump_integral_le_residual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-31T12:14:40.972247+00:00
-- url     : https://prove2.me/submissions/23c485bd-34a5-4c6f-a996-0665e936d0ee

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_e4.hex_54.Thm_AvramDividend_Classical_avram_wave4_04a_actual_intrinsic_lintegral_eq_jump_sum
import Theorems.hex_0e.hex_bd.Thm_AvramDividend_Classical_avram_wave4_04a_bv_actual_interval_total_jump_magnitudes_le_residual

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : X.BoundedVariation) :
    ∀ᵐ ω ∂P, ∀ (s t : ℝ≥0), s ≤ t →
      (∫⁻ p,
        (if s < p.1 ∧ p.1 ≤ t then ENNReal.ofReal (-p.2) else 0) ∂
        ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u,
            X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))) ≤
      ENNReal.ofReal
        (((t : ℝ) * X.drift - X.X t ω) -
          ((s : ℝ) * X.drift - X.X s ω)) := by
  filter_upwards
    [avram_wave4_04a_bv_actual_interval_total_jump_magnitudes_le_residual X hBV]
    with ω hvariation
  intro s t hst
  have hmeas :
      Measurable (fun p : ℝ≥0 × ℝ =>
        if s < p.1 ∧ p.1 ≤ t then ENNReal.ofReal (-p.2) else 0) := by
    apply Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
    · exact ENNReal.measurable_ofReal.comp (measurable_snd.neg)
    · exact measurable_const
  rw [avram_wave4_04a_actual_intrinsic_lintegral_eq_jump_sum X ω
    (fun p : ℝ≥0 × ℝ =>
      if s < p.1 ∧ p.1 ≤ t then ENNReal.ofReal (-p.2) else 0) hmeas]
  calc
    (∑' u : ℝ≥0,
      if 0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 then
        (if s < u ∧ u ≤ t then
          ENNReal.ofReal (-(X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)) else 0)
      else 0) =
      (∑' u : ℝ≥0,
        if s < u ∧ u ≤ t then
          ENNReal.ofReal (Function.leftLim
            (fun v : ℝ≥0 => X.X v ω) u - X.X u ω)
        else 0) := by
        apply tsum_congr
        intro u
        by_cases hs : s < u
        · have hpos : 0 < u :=
            lt_of_le_of_lt (show (0 : ℝ≥0) ≤ s from zero_le) hs
          by_cases ht : u ≤ t
          · by_cases hmark :
                X.X u ω - Function.leftLim
                  (fun v : ℝ≥0 => X.X v ω) u = 0
            · have hzero : Function.leftLim
                  (fun v : ℝ≥0 => X.X v ω) u - X.X u ω = 0 := by
                linarith
              simp [hs, ht, hpos, hmark, hzero]
            · simpa [hs, ht, hpos, hmark, neg_sub]
          · simp [hs, ht]
        · simp [hs]
    _ ≤ _ := hvariation s t hst
