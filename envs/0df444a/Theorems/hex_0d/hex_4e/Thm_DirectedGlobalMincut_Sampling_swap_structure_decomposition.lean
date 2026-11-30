-- Prove2me | Theorems.hex_0d.hex_4e.Thm_DirectedGlobalMincut_Sampling_swap_structure_decomposition
-- name    : DirectedGlobalMincut.Sampling.swap_structure_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:12:20.646616+00:00
-- url     : https://prove2.me/theorems/0d4e39df-0828-54fd-a0ea-ee28f3bccc84
-- title:
--   For every swap structure $R$, $\mathbf 1_T+\mathbf 1_R$ splits into two $r$-arborescences
-- statement:
--   Algorithm 1 succeeds on every swap structure.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$, and for an arc $e$ let $P_T(e)$ be the tree path between its endpoints. Let $R$ be a set of arcs of $G$ such that
--
--   1. no arc of $R$ enters $r$, and every vertex $v\ne r$ is entered by exactly one arc of $R$;
--   2. there is a bijection $\sigma:T\to R$ with $f\in P_T(\sigma(f))$ for all $f\in T$ (a perfect matching of the swap graph $H_{R,T}$).
--
--   Then
--
--   1. every rooted cut $S$ is crossed at least twice by the multiset $T+R$:
--   $$|T\cap\delta^-(S)|+|R\cap\delta^-(S)|\ \ge\ 2 ;$$
--   2. consequently there are two spanning $r$-arborescences $T_1,T_2$ with $\mathbf 1_{T_1}+\mathbf 1_{T_2}=\mathbf 1_T+\mathbf 1_R$.
--
--   By `integral_flow_swap_structure`, the integral flow $f$ produced by Lemma 3.1 is $\mathbf 1_R$ for such an $R$. This statement is then exactly what Algorithm 1 needs: the multigraph $G'$ with multiplicities $\mathbf 1_T+f$ is a union of two edge-disjoint $r$-arborescences. It isolates the combinatorial content of Lemma 3.1(b)–(c) in terms of swaps.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 3, Algorithm 1 and proof of Lemma 2.2 from Lemma 3.1, p. 3-4, together with Claim 4.1 (p. 6): for every swap structure R (in-degree one at each non-root vertex, perfect swap matching with T), 1_T + 1_R has rooted connectivity 2 and splits into two edge-disjoint r-arborescences; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem swap_structure_decomposition {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hsub : R ⊆ G.arcs) (hnr : ∀ a ∈ R, G.head a ≠ r)
    (hun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (hsurj : ∀ e ∈ R, ∃ f, σ f = e) :
    (∀ S, IsRootedCut r S → 2 ≤ (T ∩ G.enteringArcs S).card + (R ∩ G.enteringArcs S).card) ∧
    ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
