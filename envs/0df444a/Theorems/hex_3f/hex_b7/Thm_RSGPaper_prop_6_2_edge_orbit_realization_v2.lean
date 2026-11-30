-- Prove2me | Theorems.hex_3f.hex_b7.Thm_RSGPaper_prop_6_2_edge_orbit_realization_v2
-- name    : RSGPaper.prop_6_2_edge_orbit_realization_v2
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T03:15:37.86915+00:00
-- url     : https://prove2.me/theorems/3fb77060-9d51-562a-94be-06264c485104
-- title:
--   Edge-orbit realization of primitive full systems
-- statement:
--   Let $X$ be a finite set with labels $s:X\to\operatorname{Sym}(X)$ whose operation $x\triangleright y=s_x(y)$ is isomorphic to one of the three forms of Theorem 6.1, let $N=\langle s_xs_y\rangle$, fix $o\in X$, and let $J\le\operatorname{Sym}(X)$ act primitively with $N\le J$, $s_o\in J$, and every element of $J$ an automorphism of the operation. Let $G$ be a graph on $X$ with at least one edge, and let $(\tau_e)_{e\in E(G)}$ be permutations of $X$. The following are equivalent:
--
--   1. $(s_x)_{x\in X}$ together with $(\tau_e)$ is a full Riemannian system on $G$ with witness group $J$;
--   2. all of the following hold:
--      - $G$ has an edge and its edge set is invariant under $J$ (a union of $J$-orbits of pairs);
--      - at every edge $\{x,y\}$: $s_xs_y\ne s_ys_x$, and $\tau_{xy}\in J$ is an involution exchanging $x$ and $y$ that commutes with every element of $J$ fixing both $x$ and $y$;
--      - $\tau_{g(e)}=g\tau_eg^{-1}$ for all $g\in J$;
--      - $N$ together with $s_o$ and the $\tau_e$ generates $J$.
--
--   So full systems with witness group $J$ are obtained by selecting edge orbits, choosing one centralizing reversal per orbit, and transporting by conjugation.
--
--   **Formalization Note** The hypothesis that $G$ has an edge is the standing assumption of Section 6 ("Let $G$ be connected with at least one edge"). Connectivity is not assumed, because the proof of Proposition 6.2 derives it from primitivity. This version replaces `RSGPaper.prop_6_2_edge_orbit_realization`, which omitted the edge hypothesis and is false for edgeless graphs. The generation condition "the images of $s_o$ and of the conjugates of the reversals generate $J/N$" is stated as $N\vee\langle s_o,\tau_e\rangle=J$.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Proposition 6.2 (p. 13), under the standing assumption of Section 6 (G connected with at least one edge)

import Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive

open RSGRecognition

namespace RSGPaper

theorem prop_6_2_edge_orbit_realization_v2 {X : Type} [Finite X] (s : X → Equiv.Perm X)
    (hQ : FormAffine (fun x y => s x y) ∨ FormCore (fun x y => s x y) ∨
      FormClass (fun x y => s x y))
    (o : X) (J : Subgroup (Equiv.Perm X)) (hNJ : displacementGroup s ≤ J) (hoJ : s o ∈ J)
    (hJA : ∀ g ∈ J, ∀ x y : X, g (s x y) = s (g x) (g y))
    (hprim : MulAction.IsPreprimitive J X)
    (G : SimpleGraph X) (hedge : G.edgeSet.Nonempty) (τ : G.edgeSet → Equiv.Perm X) :
    (∃ σ : Index G → GraphAut G, (∀ x, (σ (.inl x)).val = s x) ∧
        (∀ e, (σ (.inr e)).val = τ e) ∧
        IsSystem G IndexKind.full σ ∧ witnessGroup G IndexKind.full σ = J) ↔
      (G.edgeSet.Nonempty ∧
        (∀ g ∈ J, ∀ x y : X, G.Adj x y → G.Adj (g x) (g y)) ∧
        (∀ (x y : X) (h : G.Adj x y),
          s x * s y ≠ s y * s x ∧
          τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ ∈ J ∧
          τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = 1 ∧
          τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ x = y ∧ τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ y = x ∧
          ∀ g ∈ J, g x = x → g y = y →
            τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * g = g * τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩) ∧
        (∀ g ∈ J, ∀ (x y : X) (h : G.Adj x y) (h' : G.Adj (g x) (g y)),
          τ ⟨s(g x, g y), G.mem_edgeSet.mpr h'⟩ = g * τ ⟨s(x, y), G.mem_edgeSet.mpr h⟩ * g⁻¹) ∧
        displacementGroup s ⊔ Subgroup.closure (insert (s o) (Set.range τ)) = J) := by sorry

end RSGPaper
