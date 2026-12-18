-- Prove2me | Theorems.hex_0d.hex_cd.Thm_ParSparseBlossom_lemma_S15
-- name    : ParSparseBlossom.lemma_S15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:32.255287+00:00
-- url     : https://prove2.me/theorems/0dcd262c-d150-5f0e-9986-5cb0c3ebf9ea
-- title:
--   Lemma S15 — $p_k\le\tilde p^{2^{k-1}}\prod_{j=0}^{k-2}[A(1+\Lambda(b^E_{k-j-1}+d^E_{k-j-1}/2))^\Delta]^{2^j}$ (corrected: locality for real $r\ge0$)
-- statement:
--   Let $G$ be a finite graph with positive weights and let the faulty-edge set $N\subseteq E$ be random with $\mathbb P[N\supseteq S]\le\tilde p^{|S|}$ for every $S\subseteq E$. Suppose that $|B_e(r)|\le A(1+\Lambda r)^\Delta$ for every edge $e$ and every **real** $r\ge0$, that $(d^E_k),(b^E_k)$ satisfy (S47) ($b^E_k\ge d^E_k>0$, increasing) and $d^E_{k+1}\ge4b^E_k+3d^E_k$ for all $k\ge1$. Then for every $k\ge1$ and every edge $e$,
--   $$\mathbb P[e\in N_k]\le\tilde p^{2^{k-1}}\prod_{j=0}^{k-2}\Big[A\big(1+\Lambda(b^E_{k-j-1}+d^E_{k-j-1}/2)\big)^\Delta\Big]^{2^j},$$
--   so $p_k=\max_e\mathbb P[e\in N_k]$ obeys the same bound.
--
--   Differences from the source:
--   - correction: locality condition for all e ∈ E and r ∈ ℤ_{≥0} (S95) → locality condition for all e ∈ E and all real r ≥ 0 (LocalityReal); reason: the proof applies the bound at the radius b^E_{k-1} + d^E_{k-1}/2, which need not be an integer. Counterexample to the printed version (DISPROOF.md): a star of 1000 edges of weight 0.3, A = 1, Λ = 1, Δ = 10, d^E_1 = 0.2, b^E_1 = 0.4, i.i.d. edges with probability p̃: the integer-radius condition holds, P[e ∈ N_2] ≈ 999 p̃² while the bound is (1.5)^{10} p̃² ≈ 57.7 p̃². With the even integer weights of p. 4, d_E is integer valued and the two conditions coincide; excluded cases: graphs that satisfy the bound only at integer radii
--   - encoding: a random faulty-edge set N with Pr[N ⊇ S] ≤ p̃^{|S|} for every S ⊆ E (S2) → a probability mass function μ on edge sets with μ{N : S ⊆ N} ≤ p̃^{|S|} (HasEdgeRate); reason: Lean convention; the same random objects
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S15, p. 25

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S15 (arXiv:2609.12262v1, p. 25), super-exponential bound on clustering of errors
(corrected locality hypothesis): let the faulty-edge set `N ⊆ E` be random with law `μ` and
`P[N ⊇ S] ≤ p̃^{|S|}` for every `S ⊆ E`. If `|B_e(r)| ≤ A(1 + Λr)^Δ` for every edge `e` and every
real `r ≥ 0` (printed: `r ∈ ℤ_{≥0}`), `b^E_k ≥ d^E_k > 0` (with (S47)) and
`d^E_{k+1} ≥ 4b^E_k + 3d^E_k` for all `k ≥ 1`, then for every `k ≥ 1` and every edge `e`,
`P[e ∈ N_k] ≤ p̃^{2^{k-1}} ∏_{j=0}^{k-2} [A(1 + Λ(b^E_{k-j-1} + d^E_{k-j-1}/2))^Δ]^{2^j}`
(so `p_k = max_e P[e ∈ N_k]` obeys the same bound). -/
theorem lemma_S15 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (μ : PMF (Set W.G.edgeSet)) (pt : ℝ) (hμ : W.HasEdgeRate μ pt) (A Λ Δ : ℝ)
    (hloc : W.LocalityReal A Λ Δ) (dE bE : ℕ → ℝ) (hsc : ScaleSeq dE bE)
    (hsep : ∀ k, 1 ≤ k → 4 * bE k + 3 * dE k ≤ dE (k + 1)) :
    ∀ k, 1 ≤ k → ∀ e : W.G.edgeSet,
      μ.toOuterMeasure {N | e ∈ W.eResid dE bE N k} ≤
        ENNReal.ofReal (pt ^ (2 ^ (k - 1)) * clusterProd A Λ Δ dE bE k) := by sorry

end ParSparseBlossom
