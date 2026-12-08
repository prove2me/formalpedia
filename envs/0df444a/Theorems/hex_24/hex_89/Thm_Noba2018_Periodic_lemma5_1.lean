-- Prove2me | Theorems.hex_24.hex_89.Thm_Noba2018_Periodic_lemma5_1
-- name    : Noba2018.Periodic.lemma5_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:45:11.578746+00:00
-- url     : https://prove2.me/theorems/24892a59-ba27-5468-8c20-685437614b0b
-- title:
--   Lemma 5.1: periodic stochastic verification
-- statement:
--   An admissible family attaining a finite nonnegative value with the indicated continuity, smoothness, generator domain and intervention inequality is optimal for every nonnegative reserve. The candidate vanishes on negative reserves.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 5.1, (5.4); generator-domain and boundary conditions explicit.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma5_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (f : ℝ → ℝ) (a : ℝ → ℕ → Ω → ℝ)
    (hzero : ∀ x < 0, f x = 0)
    (hnonneg : ∀ x, 0 ≤ f x) (hcont : ContinuousOn f (Ici 0))
    (hsmooth : KLP2012.SufficientlySmooth L f)
    (hatt : ∀ x ≥ 0, IsPolicy L x T (a x) ∧
      policyValue L q x T (a x) = ENNReal.ofReal (f x))
    (hgen : ∀ x > 0, L.GeneratorIntegrable f x ∧
      discountedGenerator L q f x+r*intervention f x ≤ 0) :
    ∀ x ≥ 0, policyValue L q x T (a x) = optimalValue L q x T := by
  sorry

end Noba2018.Periodic
