-- Prove2me | Theorems.hex_3e.hex_27.Thm_Noba2018_Periodic_smoothFitFunctionTendsZero
-- name    : Noba2018.Periodic.smoothFitFunctionTendsZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:02:58.776638+00:00
-- url     : https://prove2.me/theorems/3e2765e2-481d-5984-ac72-e1ad7cd20b6f
-- title:
--   The smooth-fit function tends to zero at infinity
-- statement:
--   The smooth-fit function tends to zero at infinity.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.smoothFitFunctionTendsZero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W)
    (hθ : 0 ≤ phi L (q+r)) (hRoot : L.ψ (phi L (q+r)) = q+r)
    (hLW : Tendsto (fun b => Real.exp (-phi L (q+r)*b)*W b) atTop (𝓝 0))
    (hLWd : Tendsto (fun b => Real.exp (-phi L (q+r)*b)*deriv W b) atTop (𝓝 0)) :
    Tendsto (h L q r W) atTop (𝓝 0) := by sorry
