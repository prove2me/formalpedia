-- Prove2me | Theorems.hex_47.hex_b8.Thm_DirectedGlobalMincut_Sampling_swap_bijection_spanning_tree
-- name    : DirectedGlobalMincut.Sampling.swap_bijection_spanning_tree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:18:30.915116+00:00
-- url     : https://prove2.me/theorems/47b8cf16-d665-5efd-b484-cc9d86bfd9f8
-- title:
--   Bijective swaps $\sigma:T\to R$, $f\in P_T(\sigma f)$, for any undirected spanning tree $R$
-- statement:
--   Bijective swaps between an arborescence and any spanning tree.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$ on $n$ vertices. For an arc $e$, let $P_T(e)$ be the set of tree arcs on the undirected path in $T$ between the endpoints of $e$. Let $R$ be any set of $n-1$ arcs that connects all vertices when directions are ignored, i.e. an undirected spanning tree. Then there is a bijection
--   $$\sigma:T\to R\qquad\text{with}\qquad f\in P_T(\sigma(f))\ \text{ for every }f\in T .$$
--   Equivalently, $(T\setminus\{f\})\cup\{\sigma(f)\}$ is an undirected spanning tree for every $f$.
--
--   The proof of Claim 4.2 finds such a perfect matching of the swap graph $H_{R,T}$ when $R$ is an $r$-arborescence. Its Hall argument only uses that $R$ connects the components of $T\setminus F$. This statement records the general form, which is the bijective basis-exchange property of graphic matroids.
--
--   **Formalization Note** The bijection is an injective map $\sigma$ from the subtype of $T$ into arcs, landing in $R$ and hitting every arc of $R$. Undirected connectivity is `UndirectedReach`; $P_T(e)$ is `pathEdges G T e`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, proof of Claim 4.2, p. 7 (perfect matching of H_{R,T} via Hall's theorem, both sides of size n-1); generalized from an r-arborescence R to any undirected spanning tree R (connected, n-1 arcs), i.e. the bijective basis-exchange property of graphic matroids (Brualdi 1969); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem swap_bijection_spanning_tree {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hR : ∀ u v, UndirectedReach G R u v) (hRc : R.card + 1 = n) :
    ∃ σ : {f // f ∈ T} → Fin m, Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ ∀ e ∈ R, ∃ f, σ f = e := by sorry

end DirectedGlobalMincut.Sampling
