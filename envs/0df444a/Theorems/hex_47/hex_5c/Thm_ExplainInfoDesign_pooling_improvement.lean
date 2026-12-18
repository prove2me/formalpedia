-- Prove2me | Theorems.hex_47.hex_5c.Thm_ExplainInfoDesign_pooling_improvement
-- name    : ExplainInfoDesign.pooling_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:25.620291+00:00
-- url     : https://prove2.me/theorems/475c7b29-57a4-52b6-9b60-09085e415862
-- title:
--   Every scheme is weakly improved by a $(d+1)$-pooling scheme with the same posterior means
-- statement:
--   Let $E$ be a real normed space of finite dimension $d$ with Lebesgue (Haar) measure, $\Theta\subseteq E$ compact and convex, and $F$ a finite absolutely continuous measure concentrated on $\Theta$. Let $\pi$ be a $K$-signaling scheme with signal probabilities $p_s$ and posterior means $\mu_s$, and let $w\in\mathbb R^K$ be arbitrary weights. Then there is a $(d+1)$-pooling $K$-signaling scheme $\pi'$ (Definition 4.1) with signal probabilities $p'_s$ such that
--
--   1. every signal $s$ with $p'_s>0$ has the same posterior mean as in $\pi$: $\mu'_s=\mu_s$;
--   2. $$\sum_{s}w_s\,p_s\ \le\ \sum_s w_s\,p'_s .$$
--
--   Taking $w_s=u(\mu_s)$ gives $U(\pi')\ge U(\pi)$, so the supremum $\mathrm{OPT}_{\mathcal I}(K)$ can be approached by $(d+1)$-pooling schemes, which is the content of Corollary 4.1 used in the proofs of Theorems 3.1, 3.2 and 4.1.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Lemma 4.1, Lemma 4.2 and Corollary 4.1 (pp. 16-17), in the form used by the conversion of Section 4.1.1

import Mathlib
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
open MeasureTheory Set

namespace ExplainInfoDesign

theorem pooling_improvement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ) (F : Measure E) [IsFiniteMeasure F]
    (hF : F Θᶜ = 0) (hFac : F ≪ volume) {K : ℕ} (π : Scheme E K) (w : Fin K → ℝ) :
    ∃ π' : Scheme E K, IsPooling (Module.finrank ℝ E + 1) Θ F π' ∧
      (∀ s, 0 < sigProb F π' s → postMean F π' s = postMean F π s) ∧
      ∑ s, w s * sigProb F π s ≤ ∑ s, w s * sigProb F π' s := by sorry

end ExplainInfoDesign
