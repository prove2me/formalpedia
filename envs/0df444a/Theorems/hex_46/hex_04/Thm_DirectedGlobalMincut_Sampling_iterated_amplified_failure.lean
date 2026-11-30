-- Prove2me | Theorems.hex_46.hex_04.Thm_DirectedGlobalMincut_Sampling_iterated_amplified_failure
-- name    : DirectedGlobalMincut.Sampling.iterated_amplified_failure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:06:55.801609+00:00
-- url     : https://prove2.me/theorems/4604361a-1ef4-5690-be62-b9e80dc0aacb
-- title:
--   $R$ repetitions: failure $\le (q(\delta^-(S))+2^{-t}(n-1)-1)^R$
-- statement:
--   Failure probability of $R$ independent repetitions of iterated marginal contraction.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$, and let $q:E\to\mathbb R_{\ge0}$. Let $\kappa$ be a Markov kernel that maps $r$-arborescences to distributions over $r$-arborescences and satisfies
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le\frac{\mathbf 1_T+q}{2}$$
--   (Lemma 2.2). Let $T_t$ be the arborescence after $t$ rounds starting from $T_0$, and let $T_t^{(1)},\dots,T_t^{(R)}$ be $R$ independent copies of $T_t$. Then for every rooted cut $S$ (that is, $S\ne\emptyset$ and $r\notin S$),
--   $$\Pr\big[\text{no }T_t^{(i)}\text{ 1-respects }S\big]\ \le\ \big(q(\delta^-(S))+2^{-t}(n-1)-1\big)^R .$$
--
--   In the proof of Theorem 1.1, $q(\delta^-(S^*))+2^{-t}(n-1)<3/2$ for a rooted minimum cut $S^*$, so the failure probability is below $2^{-R}$, and $R=O(\log n)$ repetitions succeed with high probability.
--
--   **Formalization Note** The law of $T_t$ is the $t$-fold iterate of $\mu\mapsto\mu.\mathrm{bind}\,\kappa$ applied to the point mass at $T_0$. The $R$ independent copies are encoded as the product weight $\prod_i\mu(x_i)$ on tuples $x:\mathrm{Fin}\,R\to$ arc sets.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1 (p. 3): 'Repeat the above independently O(log n) times ... With high probability, one tree 1-respects S*'; explicit failure probability for an arbitrary rooted cut; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem iterated_amplified_failure {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n))
    (hS : IsRootedCut r S) (R : ℕ) :
    ∑ x : Fin R → Finset (Fin m),
        (∏ i, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) (x i)).toReal) *
          (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤
      (∑ e ∈ G.enteringArcs S, q e + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1) ^ R := by sorry

end DirectedGlobalMincut.Sampling
