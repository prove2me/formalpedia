-- Prove2me | Theorems.hex_3a.hex_79.Thm_Noba2018_Periodic_lemma5_5
-- name    : Noba2018.Periodic.lemma5_5
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:46:29.06462+00:00
-- url     : https://prove2.me/theorems/3a792ee1-2f3a-581f-9543-0adcfaf61178
-- title:
--   Lemma 5.5: maximising the periodic intervention
-- statement:
--   The maximal intervention gain is zero up to the candidate barrier and equals the gain from paying the excess above the barrier elsewhere.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 5.5.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma5_5 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    let b := candidate L q r W
    let f := profile L q r W V b
    ∀ x ≥ 0, intervention f x =
      if x ≤ b then 0 else x-b+f b-f x := by
  sorry

end Noba2018.Periodic
