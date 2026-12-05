-- Prove2me | Theorems.hex_30.hex_f0.Thm_WeilConjectures_TraceFormula_Proj_map_eCl
-- name    : WeilConjectures.TraceFormula.Proj.map_eCl
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:49.31983+00:00
-- url     : https://prove2.me/theorems/30f0a065-1bd4-5aac-bafe-95899c533502
-- title:
--   Exact functors on Ext classes, derived version
-- statement:
--   For an exact functor $G$, quasi-isomorphisms $Y[0]\to I$ and $G(Y)[0]\to I'$ and a compatible map $\varphi:G(I)\to I'$, the image under $G$ of a class with values in $I$ is the corresponding class with values in $I'$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex DerivedCategory
universe w w' u u' v v'
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Proj.map_eCl {X Y : C} {I : CochainComplex C ℤ}
    (ι : (CochainComplex.singleFunctor C 0).obj Y ⟶ I) [IsIso (Q.map ι)] {I' : CochainComplex D ℤ}
    (ι' : (CochainComplex.singleFunctor D 0).obj (G.obj Y) ⟶ I')
    [IsIso (Q.map ι')] (φ : (G.mapHomologicalComplex _).obj I ⟶ I')
    (hφ : (G.mapCochainComplexSingleFunctor 0).inv.app Y ≫
      (G.mapHomologicalComplex _).map ι ≫ φ = ι')
    {n : ℤ} (u : (CochainComplex.singleFunctor C 0).obj X ⟶ I⟦n⟧) :
    (ShiftedHom.mk₀ _ rfl ((G.mapDerivedCategorySingleFunctor 0).inv.app X)).comp
      (((eCl ι u).map G.mapDerivedCategory).comp
        (.mk₀ _ rfl ((G.mapDerivedCategorySingleFunctor 0).hom.app Y)) (zero_add _)) (add_zero _) =
      eCl ι' ((G.mapCochainComplexSingleFunctor 0).inv.app X ≫
        (G.mapHomologicalComplex _).map u ≫
        ((G.mapHomologicalComplex _).commShiftIso n).hom.app I ≫ φ⟦n⟧') := by sorry
