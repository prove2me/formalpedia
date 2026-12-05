-- Prove2me | Theorems.hex_46.hex_d5.Thm_WeilConjectures_TraceFormula_Proj_PhiGood_single_of_res
-- name    : WeilConjectures.TraceFormula.Proj.PhiGood_single_of_res
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:38.854248+00:00
-- url     : https://prove2.me/theorems/46d5f45b-ea68-5ef5-9771-173771e0b2c2
-- title:
--   A sheaf with bijective restriction maps is good
-- statement:
--   If restriction along $i$ is bijective in all degrees for $A$, then $A[n]$ is good for the pullback $i^*$ and the constant sheaf, for every $n$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {Z Z' : Scheme.{0}} (i : Z' ⟶ Z)

theorem WeilConjectures.TraceFormula.Proj.PhiGood_single_of_res {A : SmallEtaleAbelianSheaf Z}
    (hA : ∀ q, Function.Bijective (GabberAffine.res i A q)) (n : ℤ) :
    ΦGood (res i) (VT (topEtale Z)) ((singleFunctor _ n).obj A) := by sorry
