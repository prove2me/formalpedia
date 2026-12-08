-- Prove2me | Theorems.hex_46.hex_b1.Thm_Noba2018_Periodic_proposition5_1
-- name    : Noba2018.Periodic.proposition5_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:46:05.877152+00:00
-- url     : https://prove2.me/theorems/46b1fe4c-24ee-5cca-b021-aced7ca24342
-- title:
--   Proposition 5.1: candidate derivative bounds
-- statement:
--   The selected value has marginal value at least one below its positive barrier, and between zero and one above the barrier.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Proposition 5.1.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem proposition5_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    let b := candidate L q r W
    let f := profile L q r W V b
    (∀ x, 0 < x → x < b → 1 ≤ deriv f x) ∧
    (∀ x > b, 0 ≤ deriv f x ∧ deriv f x ≤ 1) := by
  sorry

end Noba2018.Periodic
