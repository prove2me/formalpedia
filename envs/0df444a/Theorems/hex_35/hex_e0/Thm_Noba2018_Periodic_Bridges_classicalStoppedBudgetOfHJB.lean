-- Prove2me | Theorems.hex_35.hex_e0.Thm_Noba2018_Periodic_Bridges_classicalStoppedBudgetOfHJB
-- name    : Noba2018.Periodic.Bridges.classicalStoppedBudgetOfHJB
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T21:13:26.128352+00:00
-- url     : https://prove2.me/theorems/35e094a1-b15a-5dd9-9184-8fb1dc038943
-- title:
--   classicalStoppedBudgetOfHJB
-- statement:
--   Pass the exact bounded classical estimate through the smooth right regularization and cofinal stopping limits, without first moments or a Standing hypothesis.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_3b.hex_52.Thm_LoeffenRenaud2010_Bridges_real_dominated_path_budget_limits
import Theorems.hex_cc.hex_48.Thm_Noba2018_Periodic_Bridges_classicalSmoothRightAverage
import Theorems.hex_7a.hex_d8.Thm_Noba2018_Periodic_Bridges_classicalCappedSmoothGeneratorTest
import Theorems.hex_cf.hex_99.Thm_Noba2018_Periodic_Bridges_classicalShiftAverageLimit
import Theorems.hex_11.hex_df.Thm_Noba2018_Periodic_Bridges_classicalStoppedSmoothBudgetOfGenerator
import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.Bridges
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem truncatedContinuousHalfline (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hz : ∀ t < 0, f t = 0) :
    Measurable f ∧ LocallyIntegrable f volume := by
  let G := fun x => f (max 0 x)
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    exact hf.comp (continuous_const.max continuous_id).continuousOn
      (fun x _ => mem_Ici.2 (le_max_left _ _))
  have he : (Ici 0).indicator G = f := by
    funext x
    by_cases h : 0 ≤ x
    · simp [G,h]
    · simp [h,hz x (lt_of_not_ge h)]
  rw [← he]
  exact ⟨hG.measurable.indicator measurableSet_Ici,
    hG.locallyIntegrable.indicator measurableSet_Ici⟩

private theorem integrableShiftOnCompact
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    (f : ℝ → ℝ) (hfm : Measurable f) (hCont : ContinuousOn f (Ici 0))
    (hzero : ∀ y < 0, f y = 0) : Integrable (fun s => f (x+s)) μ := by
  let B := max 0 (x+b)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    (hCont.mono fun y hy => hy.1)
  have hC0 := (norm_nonneg _).trans (hC 0 ⟨le_rfl,le_max_left _ _⟩)
  apply Integrable.of_bound ((hfm.comp (measurable_const.add measurable_id)).aestronglyMeasurable) C
  filter_upwards [hμ] with s hs
  by_cases h : 0 ≤ x+s
  · exact hC _ ⟨h,(add_le_add_right hs.2 x).trans (le_max_right _ _)⟩
  · simp [hzero _ (lt_of_not_ge h),hC0]


/-- Remove the smooth approximation and the strictly positive state shift
in a bounded stopped classical budget. The exact original cash stays fixed;
the terminal converges to the right-continuous candidate even at zero. -/

theorem Noba2018.Periodic.Bridges.classicalStoppedBudgetOfHJB (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x R q : ℝ) (hq : 0 ≤ q) (hD : IsAdmissible X x D) [𝓕.IsRightContinuous]
    (H : ℝ≥0) (hH : 0 < H) (θ : Ω → ℝ≥0)
    (hStop : IsStoppingTime 𝓕 (fun ω => (θ ω : ℝ≥0∞)))
    (hHθ : ∀ ω, θ ω ≤ H)
    (hθ : ∀ ω, (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ ω t, t ≤ θ ω → x + X.X t ω ≤ R) (hR0 : 0 ≤ R)
    (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hfM : Monotone f) (hfz : ∀ t < 0, f t = 0)
    (hfC : ContinuousOn f (Ici 0)) (hfS : KLP2012.SufficientlySmooth X f)
    (hfG : ∀ t > 0, Noba2018.Periodic.discountedGenerator X q f t ≤ 0)
    (hf' : ∀ t > 0, 1 ≤ deriv f t) :
    let A := fun t ω => classicalFrozenPaid X D x ω (θ ω) t
    let T := fun ω => Real.exp (-q * (θ ω : ℝ)) * f (x + X.X (θ ω) ω - A (θ ω) ω)
    let C := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
    Integrable T P ∧ Integrable C P ∧ (∫ ω, T ω + C ω ∂P) ≤ f x := by sorry
