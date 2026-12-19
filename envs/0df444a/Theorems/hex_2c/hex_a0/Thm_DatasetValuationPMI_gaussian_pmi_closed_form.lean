-- Prove2me | Theorems.hex_2c.hex_a0.Thm_DatasetValuationPMI_gaussian_pmi_closed_form
-- name    : DatasetValuationPMI.gaussian_pmi_closed_form
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:41.906885+00:00
-- url     : https://prove2.me/theorems/2ca015d2-ad81-5c6f-999a-d2232d120622
-- title:
--   Corollary D.1 (corrected: nonsingular covariances, observed datasets in the support)
-- statement:
--   In the conditional-independence Bayesian model over the parameter space ℝ^k (Lebesgue reference measure), suppose the prior density is N(μ0,Σ0) and the posterior densities given D = d and given T = t are N(μa,Σa) and N(μb,Σb), all with positive-definite covariance, and the observed pair (d,t) has positive joint density. Then the combined precision Σa⁻¹+Σb⁻¹−Σ0⁻¹ is positive definite, for every η the PMI score U_η(d,t) equals ½(log[det Σ0 det Σ̃/(det Σa det Σb)] + μ0ᵀΣ0⁻¹μ0 + μ̃ᵀΣ̃⁻¹μ̃ − μaᵀΣa⁻¹μa − μbᵀΣb⁻¹μb), and the joint posterior density p(θ|d,t) is N(μ̃,Σ̃), where Σ̃ = (Σa⁻¹+Σb⁻¹−Σ0⁻¹)⁻¹ and μ̃ = Σ̃(Σa⁻¹μa+Σb⁻¹μb−Σ0⁻¹μ0).
--   Differences from the source:
--   - reading: the source writes N(μ,Σ) together with Σ⁻¹ and log det Σ → Lean requires Σ0, Σa, Σb to be positive definite; reason: the printed inverses and logged determinants, and a Lebesgue density for N(μ,Σ), exist only for nonsingular covariances.
--   - correction: the source conditions on D = d, T = t without a support condition → Lean requires the observed pair (d,t) to have positive joint density; reason: at a zero-density observation the joint posterior is not determined by Bayes' rule and the printed conclusion p(θ|d,t) = N(μ̃,Σ̃) can fail for the chosen version.
--   - reading: the displayed corollary does not repeat conditional independence → Lean states it inside the Section 3 Bayesian model, whose Bayes identities encode p(d,t|θ) = p(d|θ)p(t|θ); reason: the proof on p. 39 explicitly derives the joint posterior from conditional independence and Lemma 4.3.
--   - generalization: the source uses Σ̃ = (Σa⁻¹+Σb⁻¹−Σ0⁻¹)⁻¹ without comment → Lean also concludes that Σa⁻¹+Σb⁻¹−Σ0⁻¹ is positive definite; reason: this follows from the hypotheses and makes Σ̃ a genuine covariance; the source's two conclusions are both retained.
--   - encoding: the source writes Gaussian laws N(μ,Σ) → Lean states equalities of everywhere-positive density versions with respect to Lebesgue measure; reason: the Bayesian model fixes compatible density versions pointwise, and these are the continuous versions of the same laws.
-- source:
--   arXiv:2405.18253v4, Corollary D.1, p. 38

import Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian
import Definitions.hex_cc.hex_54.Def_DatasetValuationPMI_Gaussian

open MeasureTheory ProbabilityTheory Matrix

namespace DatasetValuationPMI

/-- Corollary D.1.  In a Bayesian model over the parameter space `ι → ℝ` (Lebesgue reference
measure) whose datasets are conditionally independent given the parameter, suppose the prior
density and the two separate posterior densities at the observed `(d, t)` are the nonsingular
normal densities `N(μ₀, Σ₀)`, `N(μa, Σa)`, `N(μb, Σb)`.  Then the combined precision
`Σa⁻¹ + Σb⁻¹ − Σ₀⁻¹` is positive definite, the PMI score `U_η(d, t)` equals the displayed
log-determinant/quadratic-form expression at every `η`, and the joint posterior density is the
normal density `N(μ̃, Σ̃)`. -/
theorem gaussian_pmi_closed_form
    {ι D T : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace D] [MeasurableSpace T]
    {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel (ι → ℝ) D T volume μD μT) (d : D) (t : T)
    (μ₀ μa μb : ι → ℝ) (cov₀ cova covb : Matrix ι ι ℝ)
    (hcov₀ : cov₀.PosDef) (hcova : cova.PosDef) (hcovb : covb.PosDef)
    (hprior : ∀ θ, M.prior θ = gaussianDensity μ₀ cov₀ θ)
    (hpostD : ∀ θ, M.posteriorD d θ = gaussianDensity μa cova θ)
    (hpostT : ∀ θ, M.posteriorT t θ = gaussianDensity μb covb θ)
    (hobserved : 0 < M.jointData (d, t)) :
    (cova⁻¹ + covb⁻¹ - cov₀⁻¹).PosDef ∧
      (∀ η, posteriorPMIScore M η d t = gaussianPMIClosedForm μ₀ μa μb cov₀ cova covb) ∧
      ∀ θ, M.posteriorDT d t θ =
        gaussianDensity (combinedMean μ₀ μa μb cov₀ cova covb)
          (combinedCovariance cov₀ cova covb) θ := by sorry

end DatasetValuationPMI
