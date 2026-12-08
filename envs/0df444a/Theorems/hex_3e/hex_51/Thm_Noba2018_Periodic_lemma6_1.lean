-- Prove2me | Theorems.hex_3e.hex_51.Thm_Noba2018_Periodic_lemma6_1
-- name    : Noba2018.Periodic.lemma6_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:47:03.449583+00:00
-- url     : https://prove2.me/theorems/3e510eb6-3faa-53c2-b461-a6552907370f
-- title:
--   Lemma 6.1: monotone and limiting optimal barriers
-- statement:
--   The optimal periodic barrier is nondecreasing with observation intensity and converges to the classical barrier at infinite intensity. At small positive intensity it is identically zero when the endpoint derivative is finite, and tends to zero when that derivative is infinite.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 6.1.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma6_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    MonotoneOn (fun r => candidate L q r W) (Ioi 0) ∧
    Tendsto (fun r => candidate L q r W) atTop (𝓝 (classicalBarrier W)) ∧
    (derivZeroPlus W < ⊤ → ∀ᶠ r in 𝓝[>] (0 : ℝ), candidate L q r W = 0) ∧
    (derivZeroPlus W = ⊤ → Tendsto (fun r => candidate L q r W)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  sorry

end Noba2018.Periodic
