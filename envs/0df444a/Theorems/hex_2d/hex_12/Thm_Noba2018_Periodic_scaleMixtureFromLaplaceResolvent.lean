-- Prove2me | Theorems.hex_2d.hex_12.Thm_Noba2018_Periodic_scaleMixtureFromLaplaceResolvent
-- name    : Noba2018.Periodic.scaleMixtureFromLaplaceResolvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:29:29.297526+00:00
-- url     : https://prove2.me/theorems/2d1265f8-dbd0-5064-9581-11070f4d6edf
-- title:
--   Scale mixture from laplace resolvent
-- statement:
--   Identify the original scale by uniqueness of the positive-half-line Laplace transform.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Theorems.hex_01.hex_e4.Thm_Noba2018_Periodic_laplaceMixtureResolvent
import Theorems.hex_e1.hex_fe.Thm_Noba2018_Periodic_laplaceMixtureAnalytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The Stieltjes representation of the resolvent determines the actual scale
pointwise. Add the same exponential majorant to both sides to apply the already
proved nonnegative Laplace uniqueness theorem to the signed mixture. -/

theorem Noba2018.Periodic.scaleMixtureFromLaplaceResolvent {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hα : 0 < phi L q) (hδ : 0 < deriv L.ψ (phi L q))
    (hdom : ∀ s > phi L q, q < L.ψ s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Iic 0) = 0)
    (hS : ∀ s > phi L q,
      (L.ψ s-q)⁻¹ = (deriv L.ψ (phi L q))⁻¹/(s-phi L q) - ∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) :
    ScaleMixture L q W μ := by sorry
