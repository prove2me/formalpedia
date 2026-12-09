-- Prove2me | solution 1 for Noba2021.Bridges.runningLowerRegulatorAtomicBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:12:12.390213+00:00
-- url     : https://prove2.me/submissions/96a21d8c-490f-4f0f-bbdc-a25b2efe9d4b

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Y L R : ℝ → ℝ)
    (hR : ∀ t : ℝ, R t=⨆ u : Iic t, max 0 (L u-Y u))
    (hBound : ∀ t : ℝ, BddAbove (range (fun u : Iic t => max 0 (L u-Y u))))
    (hL : Monotone L) (D : Measure ℝ) [IsFiniteMeasure D]
    (s t : ℝ) (hst : s ≤ t)
    (hY : ∀ u∈Icc s t, Y s-Y u ≤ (D (Ioc s u)).toReal) :
    R t-R s ≤ (D (Ioc s t)).toReal+L t-L s := by
  let C := (D (Ioc s t)).toReal+(L t-L s)
  have hc : 0 ≤ C := add_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hL hst))
  have hs : max 0 (L s-Y s) ≤ R s := by
    rw [hR s]
    exact le_ciSup (hBound s) ⟨s,mem_Iic.mpr le_rfl⟩
  have hRt : R t ≤ R s+C := by
    rw [hR t]
    letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
    apply ciSup_le
    intro u
    by_cases h : (u:ℝ) ≤ s
    · have h' : max 0 (L u-Y u) ≤ R s := by
        rw [hR s]
        exact le_ciSup (hBound s) ⟨u,mem_Iic.mpr h⟩
      exact h'.trans (le_add_of_nonneg_right hc)
    · apply max_le
      · exact add_nonneg ((le_max_left ..).trans hs) hc
      · have hx := hY u ⟨le_of_not_ge h,u.2⟩
        have hDt := ENNReal.toReal_mono (measure_ne_top D _) (measure_mono
          (show Ioc s (u:ℝ) ⊆ Ioc s t from fun z hz => ⟨hz.1,hz.2.trans u.2⟩))
        have hLt := hL (show (u:ℝ) ≤ t from u.2)
        have hLo := (le_max_right (0:ℝ) (L s-Y s)).trans hs
        unfold C
        linarith
  unfold C at hRt
  linarith
