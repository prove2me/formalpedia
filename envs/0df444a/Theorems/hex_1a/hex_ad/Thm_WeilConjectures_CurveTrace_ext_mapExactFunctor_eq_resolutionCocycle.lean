-- Prove2me | Theorems.hex_1a.hex_ad.Thm_WeilConjectures_CurveTrace_ext_mapExactFunctor_eq_resolutionCocycle
-- name    : WeilConjectures.CurveTrace.ext_mapExactFunctor_eq_resolutionCocycle
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:14.719497+00:00
-- url     : https://prove2.me/theorems/1aada5cb-cccb-5034-a0eb-a996bcc65e24
-- title:
--   An exact functor maps the Ext class of a resolution cocycle to the class of the mapped cocycle
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an exact functor between abelian categories with derived categories, preserving injective objects. Let $R$ be an injective resolution of $Y$, so that $F(R)$ is an injective resolution of $FY$. For every $n$-cocycle $x$ of $\operatorname{Hom}^\bullet(X[0],R)$, the image under $F$ of the class of $x$ in $\operatorname{Ext}^n(X,Y)$ is the class in $\operatorname{Ext}^n(FX,FY)$ of the mapped cocycle $F(x)$ of $\operatorname{Hom}^\bullet(FX[0],F(R))$.
-- source:
--   The Stacks Project, Derived Categories, Lemma 13.27.2 (Tag 06XR) and Section 13.18 (Tag 013G). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_36.Def_WeilConjectures_CurveTrace_ExactFunctorCocycle
import Definitions.hex_e2.hex_b8.Def_WeilConjectures_CurveTrace_ExtResolutionPresentation
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution

set_option autoImplicit false
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex
universe w w' u u' v v' t t'

theorem WeilConjectures.CurveTrace.ext_mapExactFunctor_eq_resolutionCocycle {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D] [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D] [HasExt.{w} C] [HasExt.{w'} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.PreservesInjectiveObjects] {X Y : C} (R : InjectiveResolution Y) {n : ℕ} (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n) :
    (R.extEquivCohomologyClass.symm (.mk x)).mapExactFunctor F =
      (exactMappedInjectiveResolution F R).extEquivCohomologyClass.symm
        (.mk (exactMappedResolutionCocycle F R x)) := by sorry
