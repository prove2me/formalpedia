-- Prove2me | Theorems.hex_44.hex_05.Thm_Noba2018_Periodic_scaleResolventFromPick
-- name    : Noba2018.Periodic.scaleResolventFromPick
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:47:14.978505+00:00
-- url     : https://prove2.me/theorems/4405ee23-2df7-545d-9fbf-b15f05a94bf4
-- title:
--   Scale resolvent from pick
-- statement:
--   Convert the compact Stieltjes representation into the real scale resolvent and remove any zero-frequency mass.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Theorems.hex_be.hex_15.Thm_Noba2018_Periodic_pickIntegralAnalytic
import Theorems.hex_35.hex_63.Thm_Noba2018_Periodic_pickQuotientOriginLimit
import Theorems.hex_fe.hex_61.Thm_Noba2018_Periodic_stieltjesNoEndpointAtom
import Theorems.hex_07.hex_86.Thm_Noba2018_Periodic_compactStieltjesDifferenceMeasure
import Theorems.hex_d5.hex_82.Thm_Noba2018_Periodic_compactInverseMoment

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The gap between the actual Lévy divided difference and its compact
Stieltjes reciprocal is precisely the finite positive scale resolvent measure. -/

theorem Noba2018.Periodic.scaleResolventFromPick {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hroot : L.ψ a = q)
    (hdom : ∀ s > a, q < L.ψ s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 < t)
    (hG : ∀ s > 0, s ≠ a → (L.ψ s-q)/(s-a) =
      q/a+(L.σ^2/2)*s+∫ t, s*(1+t)/(s+t) ∂μ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (u : ℝ → ℝ) (hu : Measurable u)
    (huI : ∀ x, u x ∈ Icc (0:ℝ) 1) (c : ℝ) (hc : 0 ≤ c)
    (hνI : ∀ s > 0, Integrable (fun x => (1+(s-1)*u x)⁻¹) ν)
    (hν : ∀ s > 0, (q/a+(L.σ^2/2)*s+∫ t, s*(1+t)/(s+t) ∂μ)⁻¹ =
      c+∫ x, (1+(s-1)*u x)⁻¹ ∂ν) :
    ∃ (ρ : Measure ℝ), IsFiniteMeasure ρ ∧ ρ (Iic 0) = 0 ∧ 0 < deriv L.ψ a ∧
      (∀ s > a, (L.ψ s-q)⁻¹ = (deriv L.ψ a)⁻¹/(s-a)-∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂ρ) ∧
      IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ρ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂ρ) = q⁻¹ - (a*deriv L.ψ a)⁻¹ := by sorry
