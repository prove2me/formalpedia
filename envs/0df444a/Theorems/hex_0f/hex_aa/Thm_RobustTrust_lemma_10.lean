-- Prove2me | Theorems.hex_0f.hex_aa.Thm_RobustTrust_lemma_10
-- name    : RobustTrust.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:45.779485+00:00
-- url     : https://prove2.me/theorems/0faaf3bf-426a-56e2-a78e-768bb5eb3033
-- title:
--   Lemma 10 — Assumption 1 and a full-support density of posterior types imply regularity
-- statement:
--   In the setting of Appendix B.1 (finite actions, type-independent payoff $u(a,\omega)$, types $\theta\in\Delta(\Omega)$ identified with their posteriors under $\mu_0$, $f(d\theta\mid\omega)=(\theta(\omega)/\mu_0(\omega))\bar f(d\theta)$): if $\bar f$ has full support on $\Delta(\Omega)$ and is absolutely continuous with respect to Lebesgue measure on the simplex, and Assumption 1 holds, the decision problem is regular.
--
--   Differences from the source:
--   - encoding: density with respect to Lebesgue measure on the (N − 1)-dimensional simplex → (f̄ mapped to ℝ^Ω) ≪ the (N − 1)-dimensional Hausdorff measure on ℝ^Ω; reason: on the simplex the Hausdorff measure is a constant multiple of its Lebesgue measure; only absolute continuity matters
--   - encoding: θ is the posterior induced under the reference prior μ₀ → f(dθ | ω) = (θ(ω)/μ₀(ω)) f̄(dθ) with ∫ θ f̄(dθ) = μ₀; reason: Bayes' rule as in the proof (p. 68); the barycenter condition makes the f(· | ω) probability measures
--   - encoding: finite action space → A a Fintype with a compact metric and Borel σ-algebra; reason: the model's action space is a compact metric space
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 10, p. 68 (PDF 69)

import Mathlib
import Definitions.hex_c0.hex_49.Def_RobustTrust_Extensions
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 10 (arXiv:2602.09490v3, Lemma 10, p. 68 (PDF 69)). In the setting of Appendix B.1
(finite action space, type-independent payoff `u(a, ω)`, the type `θ ∈ ∆(Ω)` identified with its
posterior under the reference prior `μ₀`), suppose `θ` has a full-support distribution `f̄` on
`∆(Ω)` with a density with respect to Lebesgue measure under `μ₀`, and Assumption 1 holds. Then
the agent's decision problem is regular.

**Formalization Note.** "Lebesgue measure on the simplex" is the `(N − 1)`-dimensional Hausdorff
measure on `ℝ^Ω` (`N = |Ω|`), which on the simplex is a constant multiple of its Lebesgue
measure; "has a density" is absolute continuity. "θ is the posterior under `μ₀`" includes the
consistency `∫ θ f̄(dθ) = μ₀`. -/
theorem lemma_10 {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (hμ₀ : ∀ ω, 0 < μ₀.1 ω)
    (A : Type) [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Fintype A]
    (u : A → Ω → ℝ) (fbar : Measure (Belief Ω)) [IsProbabilityMeasure fbar]
    (hplaus : ∀ ω, ∫ θ, θ.1 ω ∂fbar = μ₀.1 ω)
    (hfull : ∀ U : Set (Belief Ω), IsOpen U → U.Nonempty → 0 < fbar U)
    (hdens : fbar.map Subtype.val ≪ Measure.hausdorffMeasure ((Fintype.card Ω : ℝ) - 1))
    (hA1 : Assumption1 u) :
    IsRegular (posteriorTypeProblem μ₀ A u fbar) := by sorry

end RobustTrust
