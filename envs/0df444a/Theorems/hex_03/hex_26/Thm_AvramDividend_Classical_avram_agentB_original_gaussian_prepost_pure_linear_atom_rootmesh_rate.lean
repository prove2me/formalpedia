-- Prove2me | Theorems.hex_03.hex_26.Thm_AvramDividend_Classical_avram_agentB_original_gaussian_prepost_pure_linear_atom_rootmesh_rate
-- name    : AvramDividend.Classical.avram_agentB_original_gaussian_prepost_pure_linear_atom_rootmesh_rate
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T16:27:38.05151+00:00
-- url     : https://prove2.me/theorems/0326fd9f-f3cf-4b47-bee3-36a266d74411
-- title:
--   Original true stopped Gaussian pre/post gradient right-dividend first-Hermite expected atom energy has explicit root-physical-mesh bound
-- statement:
--   For the original topcap zero-jump Gaussian Lévy stochastic dividend process, arbitrary strictly pre-ruin bounded stop rho, positive source C² reserve band and actual physical m grid, the true expected nonnegative right-payment pre/post Gaussian gradient error is bounded uniformly by K sqrt(n/(m+1)). This is the concrete stochastic source-rate estimate obtained from the original discounted right-atom telescoping budget, Proved true stopped-history Gaussian weighted second moments and first-moment Young inequality and compact actual gradient Lipschitz; it is stronger than the parent L1 limit and retains genuine X,D,ruin and stop.
-- source:
--   Proved original compact band bridge 897fa659, discounted actual grid right atom mass 09f117be, original stopped Gaussian weighted Young 4dc589f5, finite weighted grid expected sum 83f2cdfa, original bounded horizon cash L1 and gradient jump 3a144162.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_agentB_original_gaussian_prepost_pure_linear_atom_rootmesh_rate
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
    let Elinear : ℕ → Ω → ℝ := fun m ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
      ∑ i ∈ Finset.range m,
        let s : ℝ≥0 := (i : ℝ≥0) * Δ
        let Z := X.X (s + Δ) ω - X.X s ω - (Δ : ℝ) * X.c
        let U := Z ^ 2 - (Δ : ℝ) * X.σ ^ 2
        let ypost := x + X.X s ω - rightLimit D s ω
        let ypre := riskProcess X x D s ω
        let e : ℝ := if s < ρ ω then Real.exp (-(q * (s : ℝ))) else 0
        |e| * |deriv w ypost - deriv w ypre| * |Z|
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ m, Integrable (Elinear m) P) ∧
      ∀ m : ℕ,
        (∫ ω, Elinear m ω ∂P) ≤
          K * Real.sqrt ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) := by sorry
