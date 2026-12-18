-- Prove2me | Theorems.hex_36.hex_89.Thm_InterdepComplexity_theorem_2_hypergraph
-- name    : InterdepComplexity.theorem_2_hypergraph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:50:57.434347+00:00
-- url     : https://prove2.me/theorems/3689c01f-c944-5d7a-aa5c-9cb5e4e0c3f9
-- title:
--   Proof of Theorem 2: for $k=2$ the Lemma 4.4 hypergraph is a graph with optional vertices
-- statement:
--   Structural facts about the matching hypergraph of Lemma 4.4 for binary signals, from the proof of Theorem 2.
--
--   Let $n$ agents have binary signals ($k=2$), let $\rho_i(s)$ be arbitrary reals, and let each $\sigma_i(s_{-i})$ be an asymmetric relation on $[2]$ (a strict order). For $\alpha\in\mathbb R$ let $E$ be the hyperedge set of Lemma 4.4,
--
--   $$
--   E=\bigcup_{i\in[n]}\{e\in E_i \mid \rho_i(s)\ge 1/\alpha \ \ \forall s\in e\},
--   $$
--
--   where $E_i$ consists of the sets $\{(s_i,s_{-i}) \mid s_i\in S\}$ with $S\subseteq[2]$ closed upwards under $\sigma_i(s_{-i})$. Then:
--
--   1. every hyperedge $e\in E$ has at most $2$ elements;
--   2. $E$ has at most $n\cdot 3\cdot 2^{n-1}$ nonempty hyperedges;
--   3. for every hyperedge $e\in E$ of size $2$, one of its two profiles $s$ forms a singleton hyperedge $\{s\}\in E$. In the paper's notation, every edge of $E''$ has an endpoint in $E'$.
--
--   These facts let the proof of Theorem 2 view $(V,E)$ as an ordinary graph $(V,E'')$ in which the profiles of $E'$ may be left unmatched. The graph has $2^n$ vertices and $O(n2^n)$ edges and can be built in $O(n2^n)$ time.
--
--   **Formalization Note.** The empty set $S=\varnothing$ also gives a member of $E_i$; it is excluded from the count in item 2, as in the paper, which counts the hyperedges a matching can use.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Theorem 2, Section 4.2.3, p. 26 (PDF 27): 'each hyperedge e in E has size at most 2', 'E contains at most n * 3 * 2^{n-1} elements', 'for every edge {(1,s_{-i}),(2,s_{-i})} in E'' we either have (1,s_{-i}) in E' or (2,s_{-i}) in E''

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations

namespace InterdepComplexity

theorem theorem_2_hypergraph {n : ℕ} (ρ : Fin n → Profile n 2 → ℝ) (σ : SignalOrders n 2)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (α : ℝ) :
    (∀ e ∈ detHyperedges ρ σ α, e.card ≤ 2) ∧
      {e | e ∈ detHyperedges ρ σ α ∧ e.Nonempty}.ncard ≤ n * 3 * 2 ^ (n - 1) ∧
      ∀ e ∈ detHyperedges ρ σ α, e.card = 2 → ∃ s ∈ e, {s} ∈ detHyperedges ρ σ α := by sorry

end InterdepComplexity
