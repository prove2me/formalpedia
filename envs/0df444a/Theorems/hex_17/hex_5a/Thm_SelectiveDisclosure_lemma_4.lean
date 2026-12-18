-- Prove2me | Theorems.hex_17.hex_5a.Thm_SelectiveDisclosure_lemma_4
-- name    : SelectiveDisclosure.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:25.345101+00:00
-- url     : https://prove2.me/theorems/175a25d6-313b-5a85-a54d-31ce11a29cb6
-- title:
--   Lemma 4 — near-optimal Bayes-plausible σ put conditional mass at least ε on the ball B(π̲, r) around a belief π̲ induced by σ*
-- statement:
--   Under Assumptions 1-2 with $\sigma^*$ the unique optimal experiment, let $\underline\pi$ be a belief induced by $\sigma^*$, $\theta$ a state and $r>0$ such that $\pi(\theta)>\underline\pi(\theta)/2$ for every $\pi\in B(\underline\pi,r)$. There exist $\eta,\varepsilon>0$ such that for every $\sigma\in\Sigma[\pi_0]$ with $\mathbb E_{\pi\sim\sigma}\overline u(\pi)>\overline V(\pi_0)-\eta$, $\sigma^\theta[B(\underline\pi,r)]\ge\varepsilon$, where $\sigma^\theta[B]=\int_B\pi(\theta)/\pi_0(\theta)\,d\sigma[\pi]$.
--
--   Differences from the source:
--   - encoding: σ*, the unique optimal experiment (Assumption 2) → a variable σstar : ProbabilityMeasure (Belief Θ) with hA2 : E.IsUniqueOptimal σstar; reason: names the object; IsUniqueOptimal is Assumption 2 together with σ* = the optimum
--   - reading: Σ[π] ⊆ Δ(Δ(Θ)), the distributions over beliefs with mean π; V̄(π₀) = max over Σ[π₀] (equation (1)) → BayesPlausible: Borel probability measures on the simplex with barycenter π₀; Vbar: the real sSup of E_σ ū over them; reason: Lemma 4's proof (p. 25) uses Portmanteau and compactness of Σ[π₀], so Σ[π₀] contains all Borel measures; the sup is attained (Carathéodory), so sSup is the printed max
--   - encoding: A finite → [Fintype A] [Nonempty A]; reason: the receiver has an action; A*(π) is then nonempty and ū, u̲ (real sSup/sInf of a finite set) are the printed max/min
--   - reading: "Suppose r is such that π(θ) > π̲(θ)/2 for every π ∈ B(π̲, r)" with π̲ and θ from Appendix D (π̲ non-credible, θ ∈ supp(π̲), u(θ) > ū(π̲)) → πl with Induces σstar πl, any θ, r with 0 < r and the ball condition; non-credibility and u(θ) > ū(π̲) are not assumed; reason: B(π, ε) is defined for ε > 0 (Appendix B); θ ∈ supp(π̲) follows from the ball condition at π = π̲; the proof uses only σ*[B(π̲, r)] > 0, which holds for every induced π̲
--   - reading: B(π̲, r), no norm named → Metric.ball for the sup-norm distance; reason: all norms on ℝ^Θ are equivalent
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Lemma 4, p. 25 (PDF 26)

import Mathlib
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

open MeasureTheory

namespace SelectiveDisclosure

/-- **Lemma 4** (arXiv:2601.05914v1, Lemma 4, p. 25, PDF 26), in the setting of Appendix D: `π̲` is
a belief induced by the unique optimal experiment `σ*` and `θ` a state. If `r > 0` is such that
`π(θ) > π̲(θ)/2` for every `π ∈ B(π̲, r)`, there exist `η, ε > 0` such that for every
`σ ∈ Σ[π₀]` with `E_{π∼σ} ū(π) > V̄(π₀) − η`, `σ^θ[B(π̲, r)] ≥ ε`. -/
theorem lemma_4 {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (πl : Belief Θ) (hπl : Induces σstar πl) (θ : Θ) (r : ℝ) (hr : 0 < r)
    (hball : ∀ π : Belief Θ, dist π πl < r → (πl : Θ → ℝ) θ / 2 < (π : Θ → ℝ) θ) :
    ∃ η > 0, ∃ ε > 0, ∀ σ : ProbabilityMeasure (Belief Θ), E.BayesPlausible σ →
      E.Vbar - η < E.expUBar σ → ε ≤ E.condOnState σ θ (Metric.ball πl r) := by sorry

end SelectiveDisclosure
