-- Prove2me | Theorems.hex_31.hex_b7.Thm_WeilConjectures_TraceFormula_Finiteness_le_ker_of_isReduced
-- name    : WeilConjectures.TraceFormula.Finiteness.le_ker_of_isReduced
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:38.927962+00:00
-- url     : https://prove2.me/theorems/31b793eb-b161-524e-8290-6db58e276cbe
-- title:
--   Maps from reduced schemes kill the ideal of their support
-- statement:
--   For an ideal sheaf $I$ on $Z$ and $g:Y\to Z$ with $Y$ reduced and image in the support of $I$, $I$ is contained in the kernel of $g$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.le_ker_of_isReduced {Y Z : Scheme.{u}} (I : Z.IdealSheafData) (g : Y ⟶ Z) [IsReduced Y]
    (hg : Set.range g ⊆ I.support) : I ≤ g.ker := by sorry
