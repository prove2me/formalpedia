-- Prove2me | Theorems.hex_0d.hex_48.Thm_WeilConjectures_Homological_exactPlusResolution_augmentation_square_of_comparison
-- name    : WeilConjectures.Homological.exactPlusResolution_augmentation_square_of_comparison
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:07.577188+00:00
-- url     : https://prove2.me/theorems/0d4823d1-06e2-5ea1-976c-5881fabcd636
-- title:
--   Augmentation square of a comparison of resolutions in $D^+$
-- statement:
--   The statement of `exactFunctor_augmentation_square_of_comparison` in $D^+$: $F^+(Y[0])\cong(FY)[0]$ followed by the augmentation into $R'$ equals $F^+$ of the augmentation into $R$, followed by the comparison $\psi$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_28.Def_WeilConjectures_Homological_ResolutionPlusComparison
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus toResolutionPlus exactPlusSingleNatIso)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : F.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
include hψ

theorem WeilConjectures.Homological.exactPlusResolution_augmentation_square_of_comparison :
    (exactPlusSingleNatIso F 0).hom.app Y ≫ toResolutionPlus R' =
      (pullPlus F).map (toResolutionPlus R) ≫ (pullQIso F (resolutionPlus R)).hom ≫
        DerivedCategory.Plus.Q.map (resolutionPlusComparison F R R' ψ) := by sorry
