-- Prove2me | Theorems.hex_2c.hex_b1.Thm_DirectedGlobalMincut_Sampling_one_respect_bound_sharp
-- name    : DirectedGlobalMincut.Sampling.one_respect_bound_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:25:30.975402+00:00
-- url     : https://prove2.me/theorems/2cb1f1dd-ce8a-5c89-ab79-49f3b09a640d
-- title:
--   Sharpness of $\Pr[X=1]\ge 2-\mathbb E[X]$: a cut with $x(\delta^{in}(S))=3/2$ and probability exactly $1/2$
-- statement:
--   The bound $\Pr[\text{1-respect}]\ge2-x(\delta^{\mathrm{in}}(S))$ is sharp.
--
--   There is a directed graph $G$ on $3$ vertices with root $0$ and $4$ arcs, a point $x$ of its arborescence polytope $\mathcal A_0$, and a rooted cut $S$ such that
--   $$x(\delta^{\mathrm{in}}(S))=\tfrac32 ,$$
--   and **every** probability distribution $(c_i,U_i)$ on spanning $0$-arborescences with marginals exactly $x$ $1$-respects $S$ with probability exactly
--   $$\Pr\big[\,|U\cap\delta^{\mathrm{in}}(S)|=1\,\big]=\tfrac12=2-x(\delta^{\mathrm{in}}(S)).$$
--
--   The example: arcs $0\to1$, $0\to2$, $1\to2$, $2\to1$, cut $S=\{1,2\}$, and $x=\tfrac12\mathbf 1_{\{0\to1,0\to2\}}+\tfrac14\mathbf 1_{\{0\to1,1\to2\}}+\tfrac14\mathbf 1_{\{0\to2,2\to1\}}$. Every arborescence crosses $S$ once or twice, so the integer Markov bound $\Pr[X=1]\ge2-\mathbb E[X]$, used in the proof of Theorem 1.1 to get probability above $1/2$ when $\mathbb E[X]<3/2$, holds with equality. The threshold $3/2$ on the expected crossing number cannot be relaxed in that argument.
--
--   **Formalization Note** The graph is given explicitly by tail and head vectors; arcs are numbered $0\to1,\ 0\to2,\ 1\to2,\ 2\to1$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Since X >= 1 is an integer, E[X] >= 2 - Pr[X = 1]'; sharpness of this bound (equality for a concrete graph and cut, for every tree distribution with the given marginals); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_bound_sharp :
    ∃ (G : Graph 3 4) (x : Fin 4 → ℝ) (S : Finset (Fin 3)),
      x ∈ arborescencePolytope G 0 ∧ IsRootedCut 0 S ∧ ∑ e ∈ G.enteringArcs S, x e = 3 / 2 ∧
      ∀ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin 4)), (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        (∀ i, IsTree G 0 (U i)) → (∀ e, ∑ i, c i * incidence (U i) e = x e) →
        ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) = 1 / 2 := by sorry

end DirectedGlobalMincut.Sampling
