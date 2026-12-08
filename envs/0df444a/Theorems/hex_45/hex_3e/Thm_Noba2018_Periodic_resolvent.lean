-- Prove2me | Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
-- name    : Noba2018.Periodic.resolvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:42:33.006058+00:00
-- url     : https://prove2.me/theorems/453e5c84-3993-5217-966a-f6fc4a12f257
-- title:
--   Section 3 (3.12)–(3.14): two-discount convolution and tilted scale
-- statement:
--   The two scale functions obey the two-discount resolvent convolution identity. The tilted second scale equals its shifted Laplace integral, is positive, and has the indicated derivative, positive also at the right boundary.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Equations (3.12)–(3.14).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem resolvent {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V) :
    (∀ x : ℝ, V x-W x = r*convolution W V 0 x) ∧
    (∀ x : ℝ, Ztilt L q r W x =
      r*(∫ y in Ioi (0 : ℝ), Real.exp (-phi L (q+r)*y)*W (x+y))) ∧
    (∀ x : ℝ, 0 < Ztilt L q r W x) ∧
    (∀ x > 0, HasDerivAt (Ztilt L q r W) (g L q r W x) x) ∧
    (∀ b ≥ 0, 0 < g L q r W b) := by
  sorry

end Noba2018.Periodic
