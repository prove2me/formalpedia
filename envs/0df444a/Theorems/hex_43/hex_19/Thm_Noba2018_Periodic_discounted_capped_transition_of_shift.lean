-- Prove2me | Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
-- name    : Noba2018.Periodic.discounted_capped_transition_of_shift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:13:51.404252+00:00
-- url     : https://prove2.me/theorems/4319443e-80e3-5b54-b6aa-46ddc32566df
-- title:
--   Discounted capped transition of shift
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_2d.hex_d3.Thm_AvramDividend_Classical_levy_uniform_capped_transition_generator_all

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem generator_translate_test
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ)
    (q a x : ℝ) :
    discountedGenerator L q (fun u => f (u-a)) (x+a) =
      discountedGenerator L q f x := by
  unfold discountedGenerator SpectrallyNegativeLevy.generator
  simp only [iteratedDeriv_comp_sub_const, deriv_comp_sub_const, add_sub_cancel_right]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [deriv_comp_sub_const]
    have h : x+a+z-a = x+z := by ring
    simp only [h,add_sub_cancel_right]

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.discounted_capped_transition_of_shift {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q a R : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hR : 0 < R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hzero : ∀ u ≤ -a, f u = 0)
     :
    ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) R,
      |Real.exp (-(q*h)) * (∫ ω, f (min (x + L.X h.toNNReal ω) (R+1)) ∂P) -
        f x - h*(discountedGenerator L q f x)| ≤ h*ε := by sorry
