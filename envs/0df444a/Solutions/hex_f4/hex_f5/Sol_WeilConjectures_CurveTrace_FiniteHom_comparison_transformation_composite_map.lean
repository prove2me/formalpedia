-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteHom.comparison_transformation_composite_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:32:10.595936+00:00
-- url     : https://prove2.me/submissions/abab67f2-a949-426d-9a44-32893875ac7a

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_4f.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteHomNaturalTransformation
import Theorems.hex_76.hex_a2.Thm_WeilConjectures_CurveTrace_FiniteHom_comparison_transformation_composite
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] comp_preservesFiniteLimits

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M)
  (F : C ⥤ D) (T : C ⥤ E) (S : E ⥤ D)
  [F.Additive] [T.Additive] [S.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits T] [PreservesFiniteLimits S]
  (α : F ⟶ T ⋙ S) (A : Action C G) (B : Action E G)
  (t : (T.mapAction G).obj A ⟶ B)

theorem _root_.solution :
    (α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
      S.map ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map t)) ≫ (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ S B).hom =
    (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map
      ((WeilConjectures.CurveTrace.FiniteHom.actionTransformation α A ≫ (Functor.mapActionComp G T S).hom.app A) ≫
        (S.mapAction G).map t) := by
  calc
    _ = (α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ S.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom) ≫
        (S.map ((WeilConjectures.CurveTrace.FiniteHom.functor σ).map t) ≫ (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ S B).hom) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ S.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom) ≫
        ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ S ((T.mapAction G).obj A)).hom ≫
          (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((S.mapAction G).map t)) :=
      congrArg ((α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ S.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom) ≫ ·)
        (WeilConjectures.CurveTrace.FiniteHom.comparison_naturality σ S t)
    _ = ((α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ S.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom) ≫
        (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ S ((T.mapAction G).obj A)).hom) ≫
          (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((S.mapAction G).map t) := (Category.assoc _ _ _).symm
    _ = ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map
        (WeilConjectures.CurveTrace.FiniteHom.actionTransformation α A ≫ (Functor.mapActionComp G T S).hom.app A)) ≫
          (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((S.mapAction G).map t) :=
      congrArg (· ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((S.mapAction G).map t))
        (WeilConjectures.CurveTrace.FiniteHom.comparison_transformation_composite σ F T S α A)
    _ = _ := (Category.assoc _ _ _).trans
      (congrArg ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ ·) ((WeilConjectures.CurveTrace.FiniteHom.functor σ).map_comp _ _).symm)

end WeilConjectures.CurveTrace.FiniteHom

end

end
