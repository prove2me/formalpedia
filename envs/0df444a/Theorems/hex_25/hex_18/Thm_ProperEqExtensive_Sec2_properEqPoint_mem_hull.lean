-- Prove2me | Theorems.hex_25.hex_18.Thm_ProperEqExtensive_Sec2_properEqPoint_mem_hull
-- name    : ProperEqExtensive.Sec2.properEqPoint_mem_hull
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:32:40.073967+00:00
-- url     : https://prove2.me/theorems/2518456d-0499-5229-9ac9-1992336dffd2
-- title:
--   Normal-form proper equilibrium points lie in $\prod_i\operatorname{conv}V_i$
-- statement:
--   Let $X=\prod_iX_i$ be a game whose strategy sets are given by finite vertex sets $V_i$, with $X_i=\operatorname{conv}V_i$ (Section 2.1). A profile of points $x$ is a normal-form proper equilibrium when $x_i=\mathbb E_{s\sim\pi_i}[s]$ for every player $i$, where $\pi$ is a proper equilibrium of the represented normal-form game, whose pure strategies are the vertices.
--
--   Every normal-form proper equilibrium is a strategy profile of the polytope game:
--
--   $$x_i\in\operatorname{conv}V_i=X_i\qquad\text{for every player } i .$$
--
--   A proper equilibrium $\pi$ is a limit of fully mixed strategy profiles, so each $\pi_i$ is a probability distribution on $V_i$, and its expected point lies in the convex hull of $V_i$. This is the basic consistency check behind the polytope-game viewpoint of Section 2.1, under which a mixed strategy over vertices is identified with its expectation.
--
--   **Formalization Note** `VGame.IsProperEqPoint` uses `NFGame.IsProperEq` of the represented normal-form game `VGame.toNF`, and the expected point `VGame.expect`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): polytope games X_i = conv V_i, identification of mixed strategies over vertices with expected points; Definition 2.5 (proper equilibrium as limit of eps-proper equilibria).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEqPoint_mem_hull {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (G : VGame ι κ) (x : ∀ i, κ i → ℝ) (hx : G.IsProperEqPoint x) :
    ∀ i, x i ∈ convexHull ℝ (G.V i : Set (κ i → ℝ)) := by sorry

end ProperEqExtensive.Sec2
