-- Prove2me | Theorems.hex_12.hex_d1.Thm_WeilConjectures_TraceFormula_Proj_mapExactFunctor_extMk
-- name    : WeilConjectures.TraceFormula.Proj.mapExactFunctor_extMk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:32:12.564236+00:00
-- url     : https://prove2.me/theorems/12d1728d-a3a7-560e-b365-858e0a7586f7
-- title:
--   Exact functors on Ext classes given by resolutions
-- statement:
--   Let $G$ be exact and $\psi:G(R)\to R'$ a map of injective resolutions. The image under $G$ of the Ext class of a cocycle $c:X\to R^n$ is the Ext class of $\psi\circ G(c)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex DerivedCategory
universe w w' u u' v v'
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (G.obj Y))
  (ψ : (G.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : G.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
omit [HasDerivedCategory C] [HasDerivedCategory D]
include hψ

theorem WeilConjectures.TraceFormula.Proj.mapExactFunctor_extMk [HasExt.{w} C] [HasExt.{w'} D] {X : C} {n : ℕ}
    (c : X ⟶ R.cocomplex.X n) (m : ℕ) (hm : n + 1 = m) (hc : c ≫ R.cocomplex.d n m = 0) :
    (R.extMk c m hm hc).mapExactFunctor G =
      R'.extMk (G.map c ≫ ψ.f n) m hm (by
        rw [Category.assoc]
        erw [ψ.comm n m]
        rw [Functor.mapHomologicalComplex_obj_d, ← G.map_comp_assoc, hc, G.map_zero,
          zero_comp]) := by sorry
