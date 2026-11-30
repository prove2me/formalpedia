-- Prove2me | Theorems.hex_19.hex_bb.Thm_DirectedGlobalMincut_Sampling_swap_pair_decomposition
-- name    : DirectedGlobalMincut.Sampling.swap_pair_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:49:12.697502+00:00
-- url     : https://prove2.me/theorems/19bb53dd-61f2-542f-b6d1-6817ec1a3bc7
-- title:
--   If $\sigma: T\to R$ is a swap bijection onto an in-degree-one set, then $T\uplus R$ splits into two arborescences
-- statement:
--   A tree plus a swap-compatible in-degree-one set splits into two arborescences.
--
--   Let $T$ be a spanning $r$-arborescence of $G$, and let $R\subseteq E(G)$ be an arc set entering every non-root vertex exactly once and the root never. Suppose there is a bijection $\sigma\colon T\to R$ with $f\in P_T(\sigma(f))$ for every $f\in T$, i.e. every tree arc can be swapped for its image. Then the multigraph with arc multiplicities $\mathbf 1_T+\mathbf 1_R$ is the union of two spanning $r$-arborescences $T_1,T_2$:
--
--   $$\mathbf 1_{T_1}+\mathbf 1_{T_2}=\mathbf 1_T+\mathbf 1_R .$$
--
--   This is the integral case of the pipeline of Sections 3–4. The pair $(R,\sigma)$ gives an integral demand flow in $H_T$ with projection $\mathbf 1_R$. Claim 4.1 makes $\mathbf 1_T+\mathbf 1_R$ rooted $2$-connected, and with $|R|=n-1$, Edmonds' theorem splits the $2n-2$ arcs into two arborescences. $R$ itself need not be an arborescence: it may consist of directed cycles, as in Figure 2.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 3, p. 3 (G' with multiplicities 1_T + f is a union of two edge-disjoint r-arborescences) combined with Claim 4.1 (p. 6) and the swap interpretation of H_T (p. 6), for integral flows given by a swap assignment; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
namespace DirectedGlobalMincut.Sampling

theorem swap_pair_decomposition {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hsub : R ⊆ G.arcs) (hroot : ∀ a ∈ R, G.head a ≠ r)
    (huniq : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ) (hsurj : ∀ e ∈ R, ∃ f, σ f = e)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) :
    ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + (if e ∈ R then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
