-- Prove2me | Theorems.hex_23.hex_cf.Thm_Noba2018_Periodic_smoothFitZeroRateLimit
-- name    : Noba2018.Periodic.smoothFitZeroRateLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:04:43.56039+00:00
-- url     : https://prove2.me/theorems/23cffbf7-890f-5202-ad10-5950694433b1
-- title:
--   smooth Fit Zero Rate Limit
-- statement:
--   Control the actual smooth-fit candidate and the limit as the Poisson observation rate changes.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.smoothFitZeroRateLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : ContinuousOn W (Ici 0))
    (hroot : ∀ r > 0, L.ψ (phi L (q+r)) = q+r)
    (hθ : Tendsto (fun r => phi L (q+r)) (𝓝[>] (0 : ℝ)) (𝓝 (phi L q)))
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun r => h L q r W b) (𝓝[>] (0 : ℝ)) (𝓝 (-(phi L q)^2)) := by sorry
