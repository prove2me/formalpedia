-- Prove2me | Theorems.hex_00.hex_20.Thm_AHU_PathProblems_lemma_5_2
-- name    : AHU.PathProblems.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:51.284218+00:00
-- url     : https://prove2.me/theorems/0020363c-b2c7-56c5-9360-3ea11a36e61e
-- title:
--   Lemma 5.2 — a lowest-cost edge leaving a tree of a spanning forest extends it to an optimal spanning tree
-- statement:
--   Let $G=(V,E)$ be a connected undirected graph on a finite vertex set and $c$ a real cost function on its edges. Let $\{(V_1,T_1),\dots,(V_k,T_k)\}$ be a spanning forest for $G$ with $k>1$, i.e. an acyclic subgraph $F\le G$ with edge set $T=\bigcup_iT_i$ whose $k>1$ connected components are the trees $(V_i,T_i)$. Let $V_1$ be one of them. Suppose $e=(v,w)$ is an edge of lowest cost in $E-T$ such that $v\in V_1$ and $w\notin V_1$: $c(e)\le c(x,y)$ for every edge $(x,y)\in E-T$ with $x\in V_1$, $y\notin V_1$. Then there is a spanning tree $H$ for $G$ which includes $T\cup\{e\}$ and is of as low a cost as any spanning tree for $G$ that includes $T$.
--
--   Differences from the source:
--   - encoding: spanning forest {(V₁, T₁), …, (V_k, T_k)} for G with k > 1, T = ∪ Tᵢ → acyclic F ≤ G (on all of V) with more than one connected component; V₁ a connected component of F; reason: the trees of a spanning forest are exactly the components of the acyclic graph with edge set T on vertex set V
--   - encoding: c a cost function on the edges (real numbers, p. 172); undirected graph G → c : Sym2 V → ℝ (values off E unused); SimpleGraph V with [Fintype V]; reason: edges are unordered pairs; AHU's graphs are finite
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 5.2, pp. 172–173

import Mathlib
import Definitions.hex_38.hex_62.Def_AHU_PathProblems_SpanningTree

namespace AHU.PathProblems

/-- **Lemma 5.2 (AHU 1974, pp. 172–173).** Let `G = (V, E)` be a connected, undirected graph and
`c` a cost function on its edges. Let `{(V₁, T₁), …, (V_k, T_k)}` be any spanning forest for `G`
with `k > 1` — here the acyclic subgraph `F ≤ G` with edge set `T = ⋃ Tᵢ`, whose `k` connected
components are the trees `(Vᵢ, Tᵢ)` — and `V₁` one of its components. Suppose `e = (v, w)` is an
edge of lowest cost in `E − T` such that `v ∈ V₁` and `w ∉ V₁`. Then there is a spanning tree for
`G` which includes `T ∪ {e}` and is of as low a cost as any spanning tree for `G` that includes
`T`. -/
theorem lemma_5_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (c : Sym2 V → ℝ) (F : SimpleGraph V) (hFG : F ≤ G) (hF : F.IsAcyclic)
    (hk : 1 < Nat.card F.ConnectedComponent) (V₁ : F.ConnectedComponent) (v w : V)
    (he : G.Adj v w) (heT : s(v, w) ∉ F.edgeSet)
    (hv : F.connectedComponentMk v = V₁) (hw : F.connectedComponentMk w ≠ V₁)
    (hmin : ∀ x y : V, G.Adj x y → s(x, y) ∉ F.edgeSet → F.connectedComponentMk x = V₁ →
      F.connectedComponentMk y ≠ V₁ → c s(v, w) ≤ c s(x, y)) :
    ∃ H : SimpleGraph V, IsSpanningTree G H ∧ F ≤ H ∧ H.Adj v w ∧
      ∀ H' : SimpleGraph V, IsSpanningTree G H' → F ≤ H' → edgeCost c H ≤ edgeCost c H' := by sorry

end AHU.PathProblems
