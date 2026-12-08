-- Prove2me | Theorems.hex_22.hex_b0.Thm_Noba2018_Periodic_lemma5_2
-- name    : Noba2018.Periodic.lemma5_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:45:23.063152+00:00
-- url     : https://prove2.me/theorems/22b02094-8030-59c1-9808-e08908a14241
-- title:
--   Lemma 5.2: generator identities for integrated scales
-- statement:
--   The generator less ordinary discount applied to the higher-discount scale and its first two primitives yields the three source identities.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 5.2, (5.7)–(5.9).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma5_2 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    ∀ y > 0,
      discountedGenerator L q V y = r*V y ∧
      discountedGenerator L q (Wbar V) y = 1+r*Wbar V y ∧
      discountedGenerator L q (Wdouble V) y = y+r*Wdouble V y := by
  sorry

end Noba2018.Periodic
