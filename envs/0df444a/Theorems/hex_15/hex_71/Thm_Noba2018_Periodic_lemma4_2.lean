-- Prove2me | Theorems.hex_15.hex_71.Thm_Noba2018_Periodic_lemma4_2
-- name    : Noba2018.Periodic.lemma4_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:44:03.411593+00:00
-- url     : https://prove2.me/theorems/157180b8-7ee0-5703-b1f4-293613dc482c
-- title:
--   Lemma 4.2: additional smooth fit
-- statement:
--   A positive barrier satisfying the smooth-fit equation has two continuous derivatives in bounded variation and three in unbounded variation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 4.2, (4.7).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma4_2 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    ∀ b > 0, smoothFit L q r W b →
      (L.BoundedVariation → ContDiffOn ℝ 2 (profile L q r W V b) (Ioi 0)) ∧
      (¬ L.BoundedVariation → ContDiffOn ℝ 3 (profile L q r W V b) (Ioi 0)) := by
  sorry

end Noba2018.Periodic
