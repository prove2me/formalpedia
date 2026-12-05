-- Prove2me | solution 1 for WeilConjectures.Etale.higherShriekBaseChange_app_eq_derived
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:04:48.58415+00:00
-- url     : https://prove2.me/submissions/ede394c6-1065-4ae1-babc-29ec20020b95

import Mathlib
import Theorems.hex_35.hex_7e.Thm_WeilConjectures_Etale_derivedBaseChange_homology_single
import Theorems.hex_ae.hex_73.Thm_WeilConjectures_Etale_shriekHigherNatIso_hom_app
import Theorems.hex_33.hex_a0.Thm_WeilConjectures_Homological_baseChange_shriekHigher_of_homology_single

attribute [local instance] WeilConjectures.Etale.derivedShriekBaseChange_preservesFiniteLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherShriekBaseChange_app_eq_derived`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso exactPlusHomologyNatIso shriekHigherNatIso rightDerivedPlusReadNatIso higherDirectImageRightDerivedNatIso)

namespace WeilConjectures.Homological

section Abstrait

variable {A B C C' D D' : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* C']
  [Category* D]
  [Category* D']
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian C']
  [Abelian D]
  [Abelian D']
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory C']
  [HasDerivedCategory D]
  [HasDerivedCategory D']
  [EnoughInjectives C]
  [EnoughInjectives C']
  (J : A ⥤ C)
  (J' : B ⥤ C')
  (I : C ⥤ C')
  (P : C ⥤ D)
  (P' : C' ⥤ D')
  (V : D ⥤ D')
  [J.Additive]
  [J'.Additive]
  [I.Additive]
  [P.Additive]
  [P'.Additive]
  [V.Additive]
  [PreservesFiniteLimits J]
  [PreservesFiniteColimits J]
  [PreservesFiniteLimits J']
  [PreservesFiniteColimits J']
  [PreservesFiniteLimits I]
  [PreservesFiniteColimits I]
  [PreservesFiniteLimits V]
  [PreservesFiniteColimits V]

end Abstrait

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

/-- The base change map for $R^q(j,p)_!$ is the cohomology of the derived base change map -/
theorem _root_.solution (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (smallEtalePullback v).map ((shriekHigherNatIso j p q).hom.app F) ≫
        (higherShriekBaseChange j p j' p' hJ hP q).app F =
      (exactPlusHomologyNatIso (smallEtalePullback v) q).inv.app
          ((smallEtalePushforward p).rightDerivedFunctorPlus.obj ((pullPlus (shriek j)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) ≫
        (DerivedCategory.Plus.homologyFunctor _ q).map
          ((derivedBaseChange hP.w).app ((pullPlus (shriek j)).obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
            (smallEtalePushforward p').rightDerivedFunctorPlus.map
              ((pullPlus (smallEtalePullback i)).map ((exactPlusSingleNatIso (shriek j) 0).hom.app F) ≫
                (exactPlusSingleNatIso (smallEtalePullback i) 0).hom.app ((shriek j).obj F) ≫
                  (DerivedCategory.Plus.singleFunctor _ 0).map
                    ((shriekCartesianIso j i u j' hJ).hom.app F) ≫
                    (exactPlusSingleNatIso (shriek j') 0).inv.app ((smallEtalePullback u).obj F))) ≫
          (shriekHigherNatIso j' p' q).hom.app ((smallEtalePullback u).obj F) := by
  rw [shriekHigherNatIso_hom_app, shriekHigherNatIso_hom_app, higherShriekBaseChange_app]
  exact baseChange_shriekHigher_of_homology_single (shriek j) (shriek j') (smallEtalePullback u)
    (smallEtalePullback i) (smallEtalePushforward p) (smallEtalePushforward p')
    (smallEtalePullback v) (derivedBaseChange hP.w) q
    (rightDerivedPlusReadNatIso (smallEtalePushforward p) q ≪≫
      (higherDirectImageRightDerivedNatIso p q).symm)
    (rightDerivedPlusReadNatIso (smallEtalePushforward p') q ≪≫
      (higherDirectImageRightDerivedNatIso p' q).symm)
    (higherDirectImageBaseChangeNat hP q) (fun G ↦ derivedBaseChange_homology_single hP G q)
    (shriekCartesianIso j i u j' hJ) F

end WeilConjectures.Etale
end

end
