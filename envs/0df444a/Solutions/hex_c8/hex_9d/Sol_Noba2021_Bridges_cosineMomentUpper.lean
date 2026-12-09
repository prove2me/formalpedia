-- Prove2me | solution 1 for Noba2021.Bridges.cosineMomentUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:51:31.176682+00:00
-- url     : https://prove2.me/submissions/45b10aa4-f113-473f-98c2-dba94e4549b9

import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Theorems.hex_55.hex_be.Thm_Noba2021_Bridges_inverseSquareTailMass
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (x : ℝ) :
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1-Real.cos (t*x))/t^2) ∂volume) ≤
      ENNReal.ofReal ((5/2) * |x|) := by
  let f (t : ℝ) := ENNReal.ofReal ((1-Real.cos (t*x))/t^2)
  change (∫⁻ t in Ioc (0:ℝ) 1, f t) ≤ _
  by_cases hx : x = 0
  · simp [hx,f]
  · have hx' : 0 < |x| := abs_pos.mpr hx
    let r : ℝ := 1 / |x|
    have hr : 0 < r := one_div_pos.mpr hx'
    have hsplit : Ioc (0:ℝ) r ∪ Ioi r = Ioi 0 := by
      ext t
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (⟨h,_⟩|h)
        · exact h
        · exact hr.trans h
      · intro h
        rcases le_or_gt t r with ht | ht
        · exact Or.inl ⟨h,ht⟩
        · exact Or.inr ht
    have hl : (∫⁻ t in Ioc (0:ℝ) r, f t) ≤ ENNReal.ofReal (|x|/2) := by
      calc
        _ ≤ ∫⁻ _ in Ioc (0:ℝ) r, ENNReal.ofReal (x^2/2) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (sq_pos_of_pos ht.1)]
          have h := (Noba2021.Bridges.cosineSecondOrderBound (t*x)).2.1
          nlinarith
        _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ,Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [r]
          rw [← sq_abs x]
          field_simp [hx'.ne'] <;> ring
    have hh : (∫⁻ t in Ioi r, f t) ≤ ENNReal.ofReal (2*|x|) := by
      calc
        _ ≤ ∫⁻ t in Ioi r, ENNReal.ofReal (2/t^2) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
            (Noba2021.Bridges.cosineSecondOrderBound (t*x)).2.2 (sq_nonneg t))
        _ = ENNReal.ofReal (2/r) := Noba2021.Bridges.inverseSquareTailMass r hr
        _ = _ := by simp [r,div_div_eq_mul_div]
    calc
      _ ≤ ∫⁻ t in Ioi (0:ℝ), f t := lintegral_mono' (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl
      _ = (∫⁻ t in Ioc (0:ℝ) r, f t) + ∫⁻ t in Ioi r, f t := by
        rw [← hsplit,lintegral_union measurableSet_Ioi (by
          rw [disjoint_left]
          exact fun _ h h' => h'.not_ge h.2)]
      _ ≤ ENNReal.ofReal (|x|/2) + ENNReal.ofReal (2*|x|) := add_le_add hl hh
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
