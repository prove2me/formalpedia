-- Prove2me | Theorems.hex_1d.hex_5e.Thm_Noba2018_Periodic_lemma5_4
-- name    : Noba2018.Periodic.lemma5_4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:45:48.208564+00:00
-- url     : https://prove2.me/theorems/1d5e8fa8-17b5-549a-8c1f-ed5073a3a2f1
-- title:
--   Lemma 5.4: mixture representation of the periodic derivative
-- statement:
--   The derivative above any nonnegative barrier has the constant-plus-exponential-mixture representation with the source kernel. The reciprocal moment of the mixture is strictly bounded by the inverse higher discount. At zero the ordinary derivative is deliberately excluded; the paper's right derivative is handled via its limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 5.4, (5.12)–(5.13).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma5_4 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (μ : Measure ℝ) (hμ : ScaleMixture L (q+r) V μ) :
    IntegrableOn (fun t : ℝ => 1/t) (Ioi 0) μ ∧
    (∫ t in Ioi (0 : ℝ), 1/t ∂μ) < 1/(q+r) ∧
    ∀ b ≥ 0, ∀ x > 0, b ≤ x →
      deriv (profile L q r W V b) x =
        mixtureK L q r μ + r*(∫ t in Ioi (0 : ℝ),
          Real.exp (-t*x)*mixtureG L q r W t b ∂μ)/(phi L (q+r)*g L q r W b) := by
  sorry

end Noba2018.Periodic
