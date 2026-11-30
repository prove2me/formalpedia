-- Prove2me | Theorems.hex_1b.hex_9f.Thm_RSGPaper_prop_3_4_four_point_closure
-- name    : RSGPaper.prop_3_4_four_point_closure
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T22:55:38.118447+00:00
-- url     : https://prove2.me/theorems/1b9f6e60-3123-538a-a86e-064a8af0b849
-- title:
--   Equivariance survives four-point closure, but not three-point closure
-- statement:
--   For a permutation group $H$ on the vertices, let $H^{(k)}$ be its $k$-closure: the permutations preserving every $H$-orbit on ordered $k$-tuples. For edge-only and full systems on a finite graph $G$:
--
--   1. if $H\le\operatorname{Aut}(G)$ is an equivariant support of a system, then $H^{(4)}\le\operatorname{Aut}(G)$ and $H^{(4)}$ is also an equivariant support of it;
--   2. if moreover the witnesses generate $H$, then $H$ is normal in $H^{(4)}$;
--   3. a subgroup maximal among the supporting subgroups of $G$ equals its four-point closure;
--   4. the exponent four cannot in general be replaced by three: there is a finite graph with a compatible edge system supported by some $H\le\operatorname{Aut}(G)$ such that $H^{(3)}$ supports no compatible edge system.
--
--   **Formalization Note** "Supporting subgroup" means a subgroup of $\operatorname{Aut}(G)$ that is an equivariant support of some system of the same kind.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Proposition 3.4 (p. 8)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure

open RSGRecognition

namespace RSGPaper

theorem prop_3_4_four_point_closure :
    (∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : IndexKind), k ≠ IndexKind.vertex →
      ∀ (H : Subgroup (Equiv.Perm V)) (σ : IdxType G k → GraphAut G),
        H ≤ GraphAut G → IsSystem G k σ → Supports G k H σ →
          kClosure 4 H ≤ GraphAut G ∧ Supports G k (kClosure 4 H) σ ∧
            (witnessGroup G k σ = H → ∀ g ∈ kClosure 4 H, ∀ h ∈ H, g * h * g⁻¹ ∈ H)) ∧
    (∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : IndexKind), k ≠ IndexKind.vertex →
      ∀ H : Subgroup (Equiv.Perm V),
        (H ≤ GraphAut G ∧ ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ Supports G k H σ) →
        (∀ H' : Subgroup (Equiv.Perm V),
          (H' ≤ GraphAut G ∧
            ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ Supports G k H' σ) →
          H ≤ H' → H' = H) →
        kClosure 4 H = H) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (H : Subgroup (Equiv.Perm V))
        (σ : IdxType G IndexKind.edge → GraphAut G),
      H ≤ GraphAut G ∧ IsSystem G IndexKind.edge σ ∧ Supports G IndexKind.edge H σ ∧
        ¬ ∃ τ : IdxType G IndexKind.edge → GraphAut G,
          IsSystem G IndexKind.edge τ ∧ Supports G IndexKind.edge (kClosure 3 H) τ) := by sorry

end RSGPaper
