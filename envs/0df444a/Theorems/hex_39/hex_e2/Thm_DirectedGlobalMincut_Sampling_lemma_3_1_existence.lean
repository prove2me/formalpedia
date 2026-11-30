-- Prove2me | Theorems.hex_39.hex_e2.Thm_DirectedGlobalMincut_Sampling_lemma_3_1_existence
-- name    : DirectedGlobalMincut.Sampling.lemma_3_1_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:06:58.365052+00:00
-- url     : https://prove2.me/theorems/39e26a21-a3e2-4aa9-b448-3dd03c718d7a
-- title:
--   Lemma 3.1 (support mixing flow), distributional form
-- statement:
--   This is the distributional content of the support mixing flow lemma (Lemma 3.1).
--
--   Let $G=(V,E)$ be a directed graph on $n$ vertices with root $r$, let $T\subseteq E$ be a spanning $r$-arborescence, and let $q:E\to\mathbb R_{\ge0}$ dominate some point $x$ of the $r$-arborescence polytope $\mathcal A_r=\mathrm{conv}\{\mathbf 1_{T'}: T'\text{ a spanning }r\text{-arborescence}\}$, i.e. $x\le q$ coordinatewise. Then there is a probability distribution on integral vectors $f:E\to\mathbb Z_{\ge0}$, supported on finitely many points, such that
--
--   1. $\mathbb E[f]\le q$ coordinatewise;
--   2. every $f$ in the support has $f(E)=n-1$;
--   3. every $f$ in the support satisfies, for every non-empty $S\subseteq V$ with $r\notin S$,
--   $$(\mathbf 1_T+f)(\delta^-(S))\ge 2 .$$
--
--   The distribution is given explicitly as convex weights $c_1,\dots,c_k$ on vectors $f_1,\dots,f_k$. It is the output distribution of the randomized algorithm of Lemma 3.1; the running-time part of the lemma is not included.
--
--   **Formalization Note** The arborescence polytope and domination are `arborescencePolytope` and `Dominates`; $(\mathbf 1_T+f)(\delta^-(S))$ is `cutWeight` of `incidence T + f`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (Support Mixing Flow), p. 3, properties (a)-(c) without the running time, proved in Section 4 (pp. 5-7) from Claims 4.1, 4.2 and flow rounding (Theorem 4.4); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
namespace DirectedGlobalMincut.Sampling

theorem lemma_3_1_existence {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (f : Fin k → Fin m → ℕ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, ∑ e, f i e = n - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + (f i e : ℝ)) S) ∧
      ∀ e, ∑ i, c i * (f i e : ℝ) ≤ q e := by sorry

end DirectedGlobalMincut.Sampling
