-- Prove2me | Theorems.hex_37.hex_8f.Thm_RSGPaper_thm_5_3_chart_kernel_bounds
-- name    : RSGPaper.thm_5_3_chart_kernel_bounds
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T23:35:34.284132+00:00
-- url     : https://prove2.me/theorems/378fdcc4-bc63-5d9c-95d8-124af1cfe8c5
-- title:
--   Rank, dimension and degree bounds for the position kernel of a chart support
-- statement:
--   Let $G$ be a connected finite graph with at least two vertices, supplied with a binary chart $V\cong\mathbb F_2^d\times\mathbb F_2^r$. Let $H\le\operatorname{Aut}(G)$ be a subgroup all of whose elements are allowed by the chart and which is an equivariant support of a compatible edge system, and let $D$ be its position kernel, the space of profiles $f$ for which $(x,u)\mapsto(x,u+f(x))$ lies in $H$. Then
--
--   1. for every nonzero $a\in\mathbb F_2^d$ that is the position difference of some edge, $\operatorname{rank}(\Delta_a|_D)\le r$, where $\Delta_af(x)=f(x)+f(x+a)$;
--   2. $\dim D\le(d+1)r$;
--   3. if $r>0$, every profile in $D$ has Boolean degree at most $1+\lfloor\log_2 r\rfloor$.
--
--   These bounds make the search space for chart supports small and underlie the recognition algorithm of the second part of Theorem 5.3.
--
--   **Formalization Note** $\operatorname{rank}(\Delta_a|_D)$ is the dimension of $\Delta_a(D)$; Boolean degree at most $k$ means that all $(k+1)$-fold derivatives vanish.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 5.3, first part (p. 10)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Dimension.Finrank

open RSGRecognition

namespace RSGPaper

theorem thm_5_3_chart_kernel_bounds {V : Type} [Finite V] (G : SimpleGraph V)
    (ch : BinaryChart V) (hconn : G.Connected) (hcard : 2 ≤ Nat.card V)
    (H : Subgroup (Equiv.Perm V)) (hH : H ≤ GraphAut G) (hchart : ∀ h ∈ H, InChart ch h)
    (σ : IdxType G IndexKind.edge → GraphAut G) (hσ : IsSystem G IndexKind.edge σ)
    (hsupp : Supports G IndexKind.edge H σ) :
    (∀ a : Pos ch.d, a ≠ 0 →
      (∃ u v : V, G.Adj u v ∧ (ch.coord v).1 = (ch.coord u).1 + a) →
        Module.finrank (ZMod 2) ((positionKernel ch H).map (delta a)) ≤ ch.r) ∧
    Module.finrank (ZMod 2) (positionKernel ch H) ≤ (ch.d + 1) * ch.r ∧
    (0 < ch.r → ∀ f ∈ positionKernel ch H, BoolDegreeLE f (1 + Nat.log 2 ch.r)) := by sorry

end RSGPaper
