-- Prove2me | Theorems.hex_1d.hex_32.Thm_DetStreamClique_MaxClique_Counting_output_card_le
-- name    : DetStreamClique.MaxClique.Counting.output_card_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:06:07.567996+00:00
-- url     : https://prove2.me/theorems/1d32759a-fe1d-5517-9947-ac539c05ebc8
-- title:
--   Bob's output has at most $2r$ vertices when $G$ and $\overline G$ have no clique above $r$
-- statement:
--   Let $B_1,\dots,B_\ell$ be blocks of size $2k$ in $V=\{0,\dots,n-1\}$ with pairwise intersections of at most one vertex, let $G$ be a base graph on $V$, and let $\pi$ be a one-way protocol for maximum clique whose output is always a clique of the combined graph, i.e. for all edge-disjoint graphs $E_A,E_B$ the vertex set $\mathrm{receive}(\mathrm{send}(E_A),E_B)$ is a clique of $E_A\cup E_B$.
--
--   Let $A=(A_1,\dots,A_\ell)$ be a tuple of $k$-subsets $A_i\subseteq B_i$, put $m=\mathrm{send}(E_A(G,A))$ where $E_A(G,A)=\bigcup_j G[A_j]$, fix a coordinate $i$, and let $A'_i$ be any member of the projected fiber $\{A''_i: \mathrm{send}(E_A(G,A''))=m\}$. Bob receives
--   $$E_B=\overline G\bigl[A'_i\setminus V_{\mathrm{Common}}|_i(m)\bigr],$$
--   the complement edges induced on $A'_i$ minus the common core.
--
--   Suppose that every clique of $G$ and every clique of the complement $\overline G$ has at most $r$ vertices. Then Bob's output satisfies
--   $$\bigl|\mathrm{receive}(m,E_B)\bigr|\le 2r.$$
--
--   This is the output bound of Lemma 3.18: the vertices of Bob's output inside $A'_i\setminus V_{\mathrm{Common}}|_i$ form a clique of $\overline G$, and those outside form a clique of $G$, because the output must be a clique for every Alice input in the fiber.
-- source:
--   Adithya Diddapur, Deterministic Streaming Lower Bounds for Approximate Maximum Clique and Maximum Independent Set, STOC 2027 submission #248, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/248.pdf, Lemma 3.18 and Claims 6–9 (pp. 18–19); deterministic part of the argument, with the probabilistic Proposition 2.1 replaced by an explicit clique bound hypothesis.

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DetStreamClique_MaxClique_HardInstance

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Counting

/-- Deterministic core of Lemma 3.18 (Claims 6–9, pp. 18–19): if every clique of the base
graph and of its complement has at most r vertices, Bob's output has at most 2r vertices. -/
theorem output_card_le {n ℓ k : ℕ} (B : BlockSystem n ℓ k) {M : Type} [Fintype M]
    (π : OneWayProtocol (Graph n) (Graph n) M (Finset (Fin n)))
    (hvalid : ProtocolCliqueValid π) (G : Graph n) (r : ℝ)
    (hG : ∀ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) → (U.card : ℝ) ≤ r)
    (hGc : ∀ U : Finset (Fin n), Gᶜ.IsClique (U : Set (Fin n)) → (U.card : ℝ) ≤ r)
    (A : Tuple B) (i : Fin ℓ) (a' : Finset (Fin n))
    (ha' : a' ∈ projectedFiber B π G (π.send (aliceGraph G A)) i) :
    ((π.receive (π.send (aliceGraph G A))
      (bobGraph B π G (π.send (aliceGraph G A)) i a')).card : ℝ) ≤ 2 * r := by sorry

end DetStreamClique.MaxClique.Counting
