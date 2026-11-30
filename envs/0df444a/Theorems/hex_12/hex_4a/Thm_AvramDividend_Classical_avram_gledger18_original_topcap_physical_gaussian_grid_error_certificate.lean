-- Prove2me | Theorems.hex_12.hex_4a.Thm_AvramDividend_Classical_avram_gledger18_original_topcap_physical_gaussian_grid_error_certificate
-- name    : AvramDividend.Classical.avram_gledger18_original_topcap_physical_gaussian_grid_error_certificate
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-10T00:22:26.490801+00:00
-- url     : https://prove2.me/theorems/124a3465-01a7-4335-b5e6-00f710864229
-- title:
--   Original top-cap Gaussian deterministic physical-grid centred ledger with vanishing expected error
-- statement:
--   For the exact original X and D, true bounded ruin-clipped stopping clock rho, strict half-open dividend cash and compact positive-reserve prefix, construct a sufficiently fine deterministic mesh whose explicitly defined Gaussian first- and second-order compensated original X.X increment sum has mean zero, whose stopped reward is integrable, and whose expected residual is at most any epsilon. The original source and the physical grid are part of the formal statement. This supplies the Gaussian stochastic ledger and physical stopped limit required by the c2a35b04 top-cap reward budget.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_gledger18_original_topcap_physical_gaussian_grid_error_certificate
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hSigmaNonzero : X.σ ≠ 0)
    (hNuZero : X.ν = 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hTopCap : C = ⊤)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (ρ : Ω → ℝ≥0)
    (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρle : ∀ ω, ρ ω ≤ τ ω)
    (j : ℕ)
    (hprefix : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < ρ ω →
      (1 : ℝ) / ((j : ℝ) + 1) ≤ riskProcess X x D t ω ∧
      riskProcess X x D t ω ≤ x + ((j : ℝ) + 1)) :
    let H : (Ω → ℝ≥0) → Ω → ℝ := fun ζ ω =>
      if ζ ω = 0 then w x else
        Real.exp (-(q * (ζ ω : ℝ))) *
          w (riskProcess X x D (ζ ω) ω) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iio (ζ ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s)))
          ∂(dividendMeasure D ω)).toReal
    ∀ ε : ℝ, 0 < ε →
      ∃ m : ℕ, 0 < m ∧
        let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
        let M : Ω → ℝ := fun ω =>
          ∑ i ∈ Finset.range m,
            let s : ℝ≥0 := (i : ℝ≥0) * Δ
            if s < ρ ω then
              let y := riskProcess X x D s ω
              let Z := X.X (s + Δ) ω - X.X s ω - (Δ : ℝ) * X.c
              Real.exp (-(q * (s : ℝ))) *
                (deriv w y * Z +
                  (iteratedDeriv 2 w y / 2) * (Z ^ 2 - (Δ : ℝ) * X.σ ^ 2))
            else 0
        Integrable M P ∧
        (∫ ω, M ω ∂P) = 0 ∧
        Integrable (H ρ) P ∧
        (∫ ω, H ρ ω - w x - M ω ∂P) ≤ ε := by sorry
