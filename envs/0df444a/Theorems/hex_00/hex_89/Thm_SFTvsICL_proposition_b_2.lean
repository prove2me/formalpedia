-- Prove2me | Theorems.hex_00.hex_89.Thm_SFTvsICL_proposition_b_2
-- name    : SFTvsICL.proposition_b_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:35.562032+00:00
-- url     : https://prove2.me/theorems/00891275-0699-5837-8c9c-7f5e45826c57
-- title:
--   Proposition B.2 — ICL as Bayesian updating: the posterior of a Gaussian prior is N(θ_ICL, Σ_ICL)
-- statement:
--   Let $\theta\sim N(\mu,\Sigma)$ ($\Sigma\succeq0$, possibly singular) and $\tilde Y=\tilde X\theta+\tilde\epsilon$, where $\tilde\epsilon\sim N(0,\tilde\sigma^2I_{\tilde N})$ is independent of $\theta$ and $\tilde\sigma>0$ (data (2.3)). Then the posterior of $\theta$ given $\tilde Y$ is $N(\theta_{\rm ICL},\Sigma_{\rm ICL})$ for almost every value of $\tilde Y$, with
--   $$\theta_{\rm ICL}=\mu+\Sigma\tilde X^\top(\tilde X\Sigma\tilde X^\top+\tilde\sigma^2I)^{-1}(\tilde Y-\tilde X\mu),\qquad \Sigma_{\rm ICL}=\Sigma-\Sigma\tilde X^\top(\tilde X\Sigma\tilde X^\top+\tilde\sigma^2I)^{-1}\tilde X\Sigma.$$
--
--   Differences from the source:
--   - reading: personalization noise ε̃_i ~ N(0, σ̃²) of (2.3) → σ̃ > 0; reason: the SFT loss (2.4) divides by σ̃², and the ICL inverse (X̃Σ_preX̃ᵀ + σ̃²I)⁻¹ needs σ̃ > 0 when X̃Σ_preX̃ᵀ is singular; the paper uses the noisy model throughout
--   - encoding: prior θ ~ N(μ, Σ), Σ possibly singular → Σ positive semidefinite; reason: a covariance matrix is positive semidefinite
--   - encoding: 'the posterior of θ is N(θ_ICL, Σ_ICL)' → condDistrib θ Ỹ P =ᵐ[law of Ỹ] (y ↦ multivariateGaussian (θ_ICL(y)) Σ_ICL); reason: the posterior is the regular conditional distribution, determined almost everywhere
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition B.2, p. 39

import Mathlib
import Definitions.hex_da.hex_aa.Def_SFTvsICL_Stat

namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory

/-- **Proposition B.2** (arXiv:2607.14371v1, p. 39). Let `θ ~ N(μ, Σ)` (`Σ` positive semidefinite,
possibly singular) and `Ỹ = X̃θ + ε̃` with `ε̃ ~ N(0, σ̃² I_Ñ)` independent of `θ` (data (2.3)).
Then the posterior of `θ` given `Ỹ` (the conditional distribution) is `N(θ_ICL(Ỹ), Σ_ICL)` with
`θ_ICL = μ + ΣX̃ᵀ(X̃ΣX̃ᵀ + σ̃²I)⁻¹(Ỹ − X̃μ)` and `Σ_ICL = Σ − ΣX̃ᵀ(X̃ΣX̃ᵀ + σ̃²I)⁻¹X̃Σ`, for almost
every value of `Ỹ`. -/
theorem proposition_b_2 {d Nt : ℕ} (Xt : Matrix (Fin Nt) (Fin d) ℝ) (μ : Vec d)
    (S : Matrix (Fin d) (Fin d) ℝ) (sigt : ℝ) (hS : S.PosSemidef) (hsigt : 0 < sigt)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Vec d) (ε : Ω → Vec Nt) (hθ : HasLaw θ (multivariateGaussian μ S) P)
    (hε : HasLaw ε (multivariateGaussian 0 (sigt ^ 2 • (1 : Matrix (Fin Nt) (Fin Nt) ℝ))) P)
    (hind : IndepFun θ ε P) :
    let Y : Ω → Vec Nt := fun ω => WithLp.toLp 2 (Xt *ᵥ (θ ω).ofLp) + ε ω
    condDistrib θ Y P =ᵐ[P.map Y] fun y =>
      multivariateGaussian (WithLp.toLp 2 (thetaICL Xt S sigt μ.ofLp y.ofLp)) (sigmaICL Xt S sigt) := by sorry

end SFTvsICL
