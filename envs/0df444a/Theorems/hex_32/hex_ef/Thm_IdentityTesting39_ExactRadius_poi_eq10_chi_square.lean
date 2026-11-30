-- Prove2me | Theorems.hex_32.hex_ef.Thm_IdentityTesting39_ExactRadius_poi_eq10_chi_square
-- name    : IdentityTesting39.ExactRadius.poi_eq10_chi_square
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:38:30.445591+00:00
-- url     : https://prove2.me/theorems/32efcd02-f213-42a2-8f5c-e5f601b99d2b
-- title:
--   The $\chi^2$ identity and bound for a bounded Poisson mixture
-- statement:
--   For every $c>0$ there is $C>0$ with the following property. Let $U\ge0$ have law $\mu$, finite second moment, mean $r>0$ and variance $v$; let $n>0$ and $R\ge0$ with $|U-r|\le R$ almost surely and $nR^2/r\le c$. Let $U'$ be an independent copy of $U$. Then
--
--   $$1+\chi^2\bigl(\mathbb E\,\mathrm{Poi}(nU),\ \mathrm{Poi}(nr)\bigr)=\mathbb E\exp\Bigl(\frac{n(U-r)(U'-r)}{r}\Bigr),\qquad \chi^2\bigl(\mathbb E\,\mathrm{Poi}(nU),\ \mathrm{Poi}(nr)\bigr)\le C\,\frac{n^2v^2}{r^2}.$$
--
--   The identity follows from the Poisson generating function; the bound controls local (bounded) scalar fluctuations through the $\chi^2$ divergence, which tensorizes over independent coordinates.
--
--   **Formalization Note** $1+\chi^2(P,Q)$ is the extended sum $\sum_m P\{m\}^2/Q\{m\}$ and $\chi^2$ is its truncated subtraction of one; the expectation over $(U,U')$ is an iterated lower Lebesgue integral.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §5, display (10) and the identity preceding it, printed pp.6–7 / PDF pp.7–8

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §5, display (10) and the identity preceding it, printed pp.6–7 / PDF pp.7–8. -/
theorem poi_eq10_chi_square (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure ℝ) (n R : ℝ), NonnegativeSecondMomentLaw μ →
        0 < n → 0 < scalarMean μ → 0 ≤ R →
        (∀ᵐ u ∂μ, |u-scalarMean μ| ≤ R) → n*R^2/scalarMean μ ≤ c →
        1 + chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) =
            ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp
              (n*(u-scalarMean μ)*(u'-scalarMean μ)/scalarMean μ)) ∂μ ∂μ ∧
        chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤
            ENNReal.ofReal (C*n^2*(scalarVariance μ)^2/(scalarMean μ)^2) := by sorry

end IdentityTesting39.ExactRadius
