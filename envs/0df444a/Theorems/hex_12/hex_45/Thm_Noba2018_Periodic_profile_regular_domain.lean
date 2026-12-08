-- Prove2me | Theorems.hex_12.hex_45.Thm_Noba2018_Periodic_profile_regular_domain
-- name    : Noba2018.Periodic.profile_regular_domain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:49:44.070916+00:00
-- url     : https://prove2.me/theorems/124545e3-e429-5dc6-8b12-e02ed3f6f479
-- title:
--   Support: regularity and generator domain of the selected profile
-- statement:
--   Every nonnegative periodic barrier has a continuous profile on nonnegative reserves and a continuously differentiable profile on positive reserves. The selected profile satisfies the source's bounded/unbounded-variation smoothness requirement, is nonnegative, vanishes on negative reserves and belongs to the jump-generator domain at every positive reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Remark 4.1, Lemma 4.2 and Section 5.1.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem profile_regular_domain {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    (∀ b ≥ 0, ContinuousOn (profile L q r W V b) (Ici 0) ∧
      ContDiffOn ℝ 1 (profile L q r W V b) (Ioi 0)) ∧
    let b := candidate L q r W
    let f := profile L q r W V b
    KLP2012.SufficientlySmooth L f ∧
    (∀ x < 0, f x = 0) ∧
    (∀ x, 0 ≤ f x) ∧
    (∀ x > 0, L.GeneratorIntegrable f x) := by
  sorry

end Noba2018.Periodic
