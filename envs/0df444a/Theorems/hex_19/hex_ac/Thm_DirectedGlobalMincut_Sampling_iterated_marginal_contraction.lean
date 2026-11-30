-- Prove2me | Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction
-- name    : DirectedGlobalMincut.Sampling.iterated_marginal_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:42.556602+00:00
-- url     : https://prove2.me/theorems/19acf5af-d4dc-433b-853d-814e68f46465
-- title:
--   Iterated marginal contraction gives a 1-respecting arborescence w.p. $>1/2$
-- statement:
--   Let $G$ be a digraph on $n$ vertices with root $r$, and let $q:E\to\mathbb R$. Let $\kappa$ be a Markov kernel on arc sets (a marginal-contraction step, abstracting Lemma 2.2). For every spanning $r$-arborescence $T$, $\kappa(T)$ is supported on spanning $r$-arborescences $T'$ and satisfies
--
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le\frac{\mathbf 1_T+q}{2}\qquad\text{coordinatewise}.$$
--
--   Start from a spanning $r$-arborescence $T_0$ and apply $\kappa$ for $t$ rounds with fresh randomness. Then $T_t$ is a spanning $r$-arborescence almost surely, and:
--
--   1. its marginals satisfy
--
--   $$p_t:=\mathbb E[\mathbf 1_{T_t}]\le(1-2^{-t})\,q+2^{-t}\,\mathbf 1_{T_0};$$
--
--   2. for every rooted cut $S$ (nonempty, $r\notin S$) with $q(\delta^-(S))<4/3$, if $2^t\ge16n$ then $T_t$ $1$-respects $S$, i.e. $|T_t\cap\delta^-(S)|=1$, with probability strictly greater than $1/2$.
--
--   This is the probabilistic core of the proof of Theorem 1.1. With $q=w/L$ and $L\le\lambda<4L/3$, a rooted minimum cut $S^*$ has $q(\delta^-(S^*))=\lambda/L<4/3$. So $\lceil\log_2(16n)\rceil$ rounds of marginal contraction produce a tree that $1$-respects $S^*$ with constant probability. Cut recovery (Theorem 2.1) then returns a rooted minimum cut.
--
--   **Formalization Note** The $t$-fold iteration is written as $(\mu\mapsto\mu.\mathrm{bind}\,\kappa)^{[t]}$ applied to the point mass at $T_0$. Expectations are finite sums over all arc sets.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1, p. 3 (iterating Lemma 2.2: p_t ≤ (1−2^{−t})q + 2^{−t}1_{T0}; with t = ⌈log2(16n)⌉, E[X] < 3/2 and T_t 1-respects S* with probability > 1/2); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem iterated_marginal_contraction {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    (∀ T ∈ ((fun μ => μ.bind κ)^[t] (PMF.pure T₀)).support, IsTree G r T) ∧
    (∀ e, ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e ≤
      (1 - (2 : ℝ)⁻¹ ^ t) * q e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e) ∧
    (∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, q e < 4 / 3 → 16 * n ≤ 2 ^ t →
      1 / 2 < ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0)) := by sorry

end DirectedGlobalMincut.Sampling
