-- Prove2me | Theorems.hex_1a.hex_20.Thm_GirthBethe_Sharp_betheEntropy_eq_half_sum_localBethe
-- name    : GirthBethe.Sharp.betheEntropy_eq_half_sum_localBethe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:05:43.424589+00:00
-- url     : https://prove2.me/theorems/1a2089c2-9a8c-4702-af08-d17518f14957
-- title:
--   Local decomposition of the Bethe entropy
-- statement:
--   Let $G=(L\sqcup R,E)$ be a finite bipartite graph and let $p=(p_e)_{e\in E}$ be any real vector indexed by the edges. For a vertex $v$ write $p_v=(p_e)_{e\ni v}$ for the local vector of weights on the edges at $v$, and let
--
--   $$S(q)=H(q)-H_c(q),\qquad H(q)=-\sum_i q_i\log q_i,\qquad H_c(q)=-\sum_i(1-q_i)\log(1-q_i)$$
--
--   be the local Bethe entropy functional. Then the Bethe entropy
--
--   $$H_B(p)=\sum_{e\in E}\bigl(-p_e\log p_e+(1-p_e)\log(1-p_e)\bigr)=\frac12\sum_{v\in L\sqcup R}S(p_v).$$
--
--   Each edge has exactly two endpoints, so each edge term is counted twice in the vertex sum. The identity explains the name 'local Bethe entropy functional': $S(p_v)$ is the contribution of the vertex $v$ to the global Bethe entropy.
--
--   **Formalization Note** Logarithms follow Mathlib's convention $\log 0=0$; no constraint on $p$ is needed.
-- source:
--   Jain–Dong, Optimal girth-dependent bounds for the Bethe approximation of the permanent (STOC 2027 submission #705), §2.1, equation (2.1), p. 5 (after Definition 2.1); cf. Vontobel, Lemma 21.

import Mathlib
import Definitions.hex_e3.hex_c5.Def_GirthBethe_Sharp_BipartiteGraph
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals

open Finset

namespace GirthBethe.Sharp

/-- Equation (2.1): the Bethe entropy is half the sum of the local Bethe entropy functionals
`S(p_v)` over all vertices. -/
theorem betheEntropy_eq_half_sum_localBethe {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) (p : Edge E → ℝ) :
    betheEntropy E p = (1 / 2 : ℝ) * ∑ v : L ⊕ R, localBethe (localVec p v) := by sorry

end GirthBethe.Sharp
