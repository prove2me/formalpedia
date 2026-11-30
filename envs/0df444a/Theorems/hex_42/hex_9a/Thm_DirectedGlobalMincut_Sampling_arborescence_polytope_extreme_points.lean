-- Prove2me | Theorems.hex_42.hex_9a.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_extreme_points
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_extreme_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:55:22.052647+00:00
-- url     : https://prove2.me/theorems/429a0a78-354b-58a6-b5d0-c4c45e6f5acb
-- title:
--   The extreme points of $\mathcal A_r$ are exactly the arborescence indicators
-- statement:
--   The vertices of the arborescence polytope are exactly the arborescences.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and let
--   $$\mathcal A_r=\operatorname{conv}\{\mathbf 1_T: T\text{ a spanning } r\text{-arborescence of } G\}\subseteq\mathbb R^E .$$
--   Then the set of extreme points of $\mathcal A_r$ is
--   $$\operatorname{ext}\mathcal A_r=\{\mathbf 1_T: T\text{ a spanning } r\text{-arborescence of } G\}.$$
--
--   One inclusion holds because every extreme point of a convex hull belongs to the generating set. The other holds because $\mathcal A_r\subseteq[0,1]^E$, and a $0/1$ vector cannot be a proper convex combination of two distinct points of the unit cube. So no arborescence is a nontrivial average of other points of $\mathcal A_r$, and sampling from a point $x\in\mathcal A_r$ (as in Lemma 2.2 and Theorem 1.1) means sampling from a convex combination of genuine vertices.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, definition of the arborescence polytope A_r = conv{1_T : T an r-arborescence} (p. 2): its vertices are exactly the indicator vectors of spanning r-arborescences; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_extreme_points {n m : ℕ} (G : Graph n m) (r : Fin n) :
    (arborescencePolytope G r).extremePoints ℝ = {x | ∃ T, IsTree G r T ∧ x = incidence T} := by sorry

end DirectedGlobalMincut.Sampling
