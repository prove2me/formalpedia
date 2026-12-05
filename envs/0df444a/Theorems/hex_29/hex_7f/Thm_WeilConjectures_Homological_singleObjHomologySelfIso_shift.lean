-- Prove2me | Theorems.hex_29.hex_7f.Thm_WeilConjectures_Homological_singleObjHomologySelfIso_shift
-- name    : WeilConjectures.Homological.singleObjHomologySelfIso_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:32:11.365436+00:00
-- url     : https://prove2.me/theorems/297f84b2-53fb-51b1-9e0e-828a15fca96d
-- title:
--   The identification $H^nS_n\cong\mathrm{id}$ commutes with shifts on cochain complexes
-- statement:
--   The statement of `singleFunctorCompHomologyFunctorIso_shift` on cochain complexes indexed by $\mathbb Z$, with `singleObjHomologySelfIso`.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C]

theorem WeilConjectures.Homological.singleObjHomologySelfIso_shift (n : ℤ) (W : C) :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map
        (((CochainComplex.singleFunctors C).shiftIso 1 n (n + 1) (by omega)).hom.app W) ≫
      (singleObjHomologySelfIso (ComplexShape.up ℤ) n W).hom =
    ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n (n + 1) (by omega)).hom.app
        ((HomologicalComplex.single C (ComplexShape.up ℤ) (n + 1)).obj W) ≫
      (singleObjHomologySelfIso (ComplexShape.up ℤ) (n + 1) W).hom := by sorry
