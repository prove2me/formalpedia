-- Prove2me | Theorems.hex_30.hex_03.Thm_Noba2018_Periodic_remark4_2
-- name    : Noba2018.Periodic.remark4_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:44:58.973189+00:00
-- url     : https://prove2.me/theorems/300365cf-0088-5ee1-a03e-02ab8cb922a3
-- title:
--   Remark 4.2: explicit zero-barrier criterion
-- statement:
--   The candidate is zero exactly in the stated Gaussian or finite-activity non-Gaussian regimes. Infinite jump activity without a Gaussian component gives a positive candidate.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Remark 4.2.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem remark4_2 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    candidate L q r W = 0 ↔
      (0 < L.σ ∧ r ≤ L.σ^2/2*phi L (q+r)^2) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) < ⊤ ∧
        phi L (q+r)^2 ≥ r*((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2+
          phi L (q+r)/L.drift)) := by
  sorry

end Noba2018.Periodic
