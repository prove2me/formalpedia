-- Prove2me | Theorems.hex_07.hex_5b.Thm_Noba2018_Periodic_Bridges_causalPrimitiveGeneratorCommute
-- name    : Noba2018.Periodic.Bridges.causalPrimitiveGeneratorCommute
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:54:45.593389+00:00
-- url     : https://prove2.me/theorems/075b4467-c1bb-501d-b74a-5ed04c7891bd
-- title:
--   Commute a causal convolution through the discounted generator
-- statement:
--   Combine derivative convolution identities and the integrable signed kernel using Fubini, then insert the constant primitive forcing.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalPrimitiveGeneratorCommute {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) [SFinite L.ν]
    (d s : ℝ) (U C ρ : ℝ → ℝ) :
    let μ := volume.restrict (Ioo (0 : ℝ) s)
    let ν := L.ν.restrict (Iio (0 : ℝ))
    let J := SpectrallyNegativeLevy.generatorIntegrand
    let B (p : ℝ × ℝ) := ρ p.1*J U (s-p.1) p.2
    let U₂ (u : ℝ) := (L.σ^2/2)*iteratedDeriv 2 U (s-u)
    let U₁ (u : ℝ) := deriv U (s-u)
    let U₀ (u : ℝ) := U (s-u)
    Integrable (fun u => ρ u*U₂ u) μ →
    Integrable (fun u => ρ u*U₁ u) μ →
    Integrable (fun u => ρ u*U₀ u) μ →
    (L.σ^2/2)*iteratedDeriv 2 C s = (∫ u, ρ u*U₂ u ∂μ) →
    deriv C s = (∫ u, ρ u*U₁ u ∂μ) →
    C s = (∫ u, ρ u*U₀ u ∂μ) →
    Integrable B (μ.prod ν) →
    (∀ᵐ z ∂ν, J C s z = ∫ u, B (u,z) ∂μ) →
    (∀ t > 0, discountedGenerator L d U t = 1) →
    discountedGenerator L d C s = ∫ u in Ioo (0 : ℝ) s, ρ u := by sorry
