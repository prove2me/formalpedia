-- Prove2me | Theorems.hex_35.hex_e6.Thm_BourgainUnion_Euclidean_Route_hyperplane_collapse
-- name    : BourgainUnion.Euclidean.Route.hyperplane_collapse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:28.567609+00:00
-- url     : https://prove2.me/theorems/35e63bb6-052a-473e-a941-d167fbae4f64
-- title:
--   Collapse above the hyperplane (Corollary 2.2, target $\ell_2$)
-- statement:
--   There are constants $a,b>0$ and a map $\psi:\ell_2\times\mathbb R\to\ell_2$ such that
--
--   1. $\psi(u,0)=0$ for every $u\in\ell_2$;
--   2. for all $u,v\in\ell_2$ and all heights $h,j\ge0$,
--   $$a\,\min\{\|u-v\|+|h-j|,\;h+j\}\;\le\;\|\psi(u,h)-\psi(v,j)\|\;\le\;b\,\min\{\|u-v\|+|h-j|,\;h+j\}.$$
--
--   This is Corollary 2.2 of the source for the infinite-dimensional space $\ell_2$: it collapses the hyperplane $\ell_2\times\{0\}$ of the half-space $\ell_2\times[0,\infty)$ to a point while distorting the resulting quotient metric by a bounded factor. It is the gluing device of the Voronoi-cell construction of Theorem 2.6.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, Corollary 2.2, p. 5

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Definitions.hex_96.hex_f8.Def_BourgainUnion_Euclidean_VoronoiModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- A concrete collapse map above the hyperplane `ℓ² × {0}` (Corollary 2.2 for the target `ℓ²`). -/
theorem hyperplane_collapse : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∃ ψ : H2 → ℝ → H2, HyperplaneCollapse a b ψ := by sorry

end BourgainUnion.Euclidean.Route
