-- Prove2me | Theorems.hex_43.hex_f0.Thm_ExplainInfoDesign_extreme_moments_pooling
-- name    : ExplainInfoDesign.extreme_moments_pooling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:37.772716+00:00
-- url     : https://prove2.me/theorems/43f07640-6b08-5c31-abc4-2b4f78932c9d
-- title:
--   Extreme points of the fixed-mean moment set are $(d+1)$-pooling
-- statement:
--   Let $E$ be a real normed space of finite dimension $d$ with Lebesgue (Haar) measure, $\Theta\subseteq E$ compact and convex, and $F$ a finite measure on $E$, concentrated on $\Theta$ and absolutely continuous. Fix target points $\mu_1,\dots,\mu_K\in E$ and consider the set
--   $$\Phi=\{M(\pi):\pi\text{ a }K\text{-signaling scheme}\}\cap\{x:\ x^{(1)}_s=x^{(0)}_s\,\mu_s\ \ \forall s\},$$
--   where $M(\pi)_s=(x^{(0)}_s,x^{(1)}_s)=\big(\int\pi(s\mid\theta)dF,\int\pi(s\mid\theta)\theta\,dF\big)$; thus $\Phi$ collects the moment vectors of schemes in which every signal of positive probability has posterior mean $\mu_s$. Then every extreme point $x$ of $\Phi$ is $x=M(\pi)$ for a scheme $\pi$ that is $(d+1)$-pooling (Definition 4.1): $\Theta$ is covered by finitely many convex parts overlapping only in $F$-null sets, every signal is sent only in its own part, each part carries at most $d+1$ signals of positive probability, and their posterior means lie in the part.
--
--   This is the structural fact behind Lemma 4.2 and Corollary 4.1, stated for the convex set of schemes with prescribed posterior means.
--
--   **Formalization Note** `IsPooling (finrank ℝ E + 1) Θ F π`; extreme points are taken in the real vector space `Fin K → ℝ × E`.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Lemma 4.2 (p. 17, adapting Kleiner et al. 2025, Proposition 1), fixed-posterior-mean form

import Mathlib
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
open MeasureTheory Set

namespace ExplainInfoDesign

theorem extreme_moments_pooling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ) (F : Measure E) [IsFiniteMeasure F]
    (hF : F Θᶜ = 0) (hFac : F ≪ volume) (K : ℕ) (μ : Fin K → E) (x : Fin K → ℝ × E)
    (hx : x ∈ Set.extremePoints ℝ ((Set.range fun π : Scheme E K => fun s : Fin K =>
        (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)) ∩ {y | ∀ s, (y s).2 = (y s).1 • μ s})) :
    ∃ π : Scheme E K, (fun s : Fin K => (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)) = x ∧
      IsPooling (Module.finrank ℝ E + 1) Θ F π := by sorry

end ExplainInfoDesign
