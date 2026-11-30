-- Prove2me | Theorems.hex_11.hex_3f.Thm_DirectedGlobalMincut_Sampling_one_respect_exact_guess
-- name    : DirectedGlobalMincut.Sampling.one_respect_exact_guess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:03:16.13272+00:00
-- url     : https://prove2.me/theorems/113f4b1c-5b03-56b0-b9ff-7c9263dec65d
-- title:
--   Exact guess: $\Pr[T_t$ 1-respects $S]\ge1-2^{-t}(n-2)$ when $q(\delta^-(S))\le1$
-- statement:
--   With an exact guess, iterated marginal contraction 1-respects the cut with high probability.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$, and let $q\in\mathbb R^E$. Suppose $\kappa$ is a marginal contraction kernel for $q$: it maps every spanning $r$-arborescence $T$ to a random spanning $r$-arborescence $T'$ with
--   $$\mathbb E[\mathbf 1_{T'}\mid T]\le\frac{\mathbf 1_T+q}{2}.$$
--   Let $T_t$ be the result of $t$ rounds started from an arborescence $T_0$. If $S$ is a rooted cut with $q(\delta^-(S))\le1$, then
--   $$\Pr[T_t\ \text{1-respects}\ S]\ \ge\ 1-2^{-t}(n-2).$$
--
--   In the proof of Theorem 1.1, $q=w/L$ and $q(\delta^-(S^*))=\lambda/L$ for a rooted minimum cut $S^*$, so the hypothesis holds exactly when the guess is exact, $L=\lambda$. The computation is that of the paper: $X=|T_t\cap\delta^-(S)|$ satisfies
--   $$\mathbb E[X]\le(1-2^{-t})\,q(\delta^-(S))+2^{-t}(n-1)\le1+2^{-t}(n-2),$$
--   and $\Pr[X=1]\ge2-\mathbb E[X]$. With $t=\lceil\log_2(n/\delta)\rceil$ rounds the failure probability is below $\delta$, so a single run succeeds with high probability and no repetition is needed.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3): E[X] <= q(delta^-(S*)) + 2^{-t}(n-1) and Pr[X = 1] >= 2 - E[X]; in the exact case q(delta^-(S)) <= 1 (e.g. L = lambda) this gives Pr[T_t 1-respects S] >= 1 - 2^{-t}(n-2); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_exact_guess {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n))
    (hS : IsRootedCut r S) (hQ : ∑ e ∈ G.enteringArcs S, q e ≤ 1) :
    1 - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2) ≤
      ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
