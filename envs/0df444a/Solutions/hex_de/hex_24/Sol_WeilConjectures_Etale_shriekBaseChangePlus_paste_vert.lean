-- Prove2me | solution 1 for WeilConjectures.Etale.shriekBaseChangePlus_paste_vert
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:10.888271+00:00
-- url     : https://prove2.me/submissions/205fd2ec-5035-4b04-8fb1-8431ed363ad9

import Mathlib
import Definitions.hex_fb.hex_62.Def_WeilConjectures_Etale_ShriekBaseChangePlusPasteVertDefs
import Theorems.hex_c7.hex_0e.Thm_WeilConjectures_Etale_shriekCartesianIso_paste_vert
import Theorems.hex_83.hex_ee.Thm_WeilConjectures_Homological_derivedSquareIso_paste_vert
import Theorems.hex_d2.hex_20.Thm_WeilConjectures_Homological_derivedSquareIso_symm

attribute [local instance] WeilConjectures.Etale.o3bc5fgSolShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekBaseChangePlus_paste_vert`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.TraceFormula.Additivity (pullPlus)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)

section Collage

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C'] [Abelian A] [Abelian B] [Abelian C] [Abelian A'] [Abelian B']
  [Abelian C'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory A'] [HasDerivedCategory B'] [HasDerivedCategory C']
  {J : A ⥤ B} {K : B ⥤ C} {JK : A ⥤ C} {J' : A' ⥤ B'} {K' : B' ⥤ C'} {JK' : A' ⥤ C'}
  {u : A ⥤ A'} {p : B ⥤ B'} {x : C ⥤ C'}
  [J.Additive] [K.Additive] [JK.Additive] [J'.Additive] [K'.Additive] [JK'.Additive]
  [u.Additive] [p.Additive] [x.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J] [PreservesFiniteLimits K]
  [PreservesFiniteColimits K] [PreservesFiniteLimits JK] [PreservesFiniteColimits JK]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J'] [PreservesFiniteLimits K']
  [PreservesFiniteColimits K'] [PreservesFiniteLimits JK'] [PreservesFiniteColimits JK']
  [PreservesFiniteLimits u] [PreservesFiniteColimits u] [PreservesFiniteLimits p]
  [PreservesFiniteColimits p] [PreservesFiniteLimits x] [PreservesFiniteColimits x]

end Collage

section Symetrie

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

end Symetrie

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Faisceaux

variable {U P X U' P' X' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X}
  [IsOpenImmersion jP] {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in

/-- The base change isomorphism of $j_!$ is transitive for vertical pasting -/
theorem _root_.solution (hj : IsPullback vU j' j vP) (hP : IsPullback vP jP' jP vX)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (shriekBaseChangePlus (hj.paste_vert hP)).hom.app K =
      (pullPlus (smallEtalePullback vX)).map
          ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K) ≫
        (shriekBaseChangePlus hP).hom.app ((pullPlus (shriek j)).obj K) ≫
        (pullPlus (shriek jP')).map ((shriekBaseChangePlus hj).hom.app K) ≫
        (WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j' jP').inv.app
          ((pullPlus (smallEtalePullback vU)).obj K) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hσ : ∀ {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {i : P' ⟶ P} {u : U' ⟶ U}
      {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i)
      (N : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)),
      DerivedCategory.Plus.ι.map ((shriekBaseChangePlus h).hom.app N) =
        (derivedSquareIso (shriekCartesianIso j i u j' h)).hom.app (DerivedCategory.Plus.ι.obj N) := by
    intro U P U' P' j _ i u j' _ h N
    refine (congrArg (fun t ↦ t.app N)
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
        (X := pullPlus (shriek j) ⋙ pullPlus (smallEtalePullback i))
        (Y := pullPlus (smallEtalePullback u) ⋙ pullPlus (shriek j'))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          (derivedSquareIso (shriekCartesianIso j i u j' h).symm)).inv)).trans ?_
    rw [derivedSquareIso_symm]
    rfl
  have hc : ∀ {U P X : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (k : P ⟶ X) [IsOpenImmersion k]
      (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)),
      DerivedCategory.Plus.ι.map
          ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j k).hom.app M) =
        (derivedNatIso (shriekCompIso j k)).hom.app (DerivedCategory.Plus.ι.obj M) ≫
          (derivedCompIso (shriek j) (shriek k)).inv.app (DerivedCategory.Plus.ι.obj M) := by
    intro U P X j _ k _ M
    exact congrArg (fun t ↦ t.app M)
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
        (X := pullPlus (shriek (j ≫ k))) (Y := pullPlus (shriek j) ⋙ pullPlus (shriek k))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          (derivedNatIso (shriekCompIso j k) ≪≫ (derivedCompIso (shriek j) (shriek k)).symm)).hom)
  have hc' : ∀ {U P X : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (k : P ⟶ X) [IsOpenImmersion k]
      (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)),
      DerivedCategory.Plus.ι.map
          ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j k).inv.app M) =
        (derivedCompIso (shriek j) (shriek k)).hom.app (DerivedCategory.Plus.ι.obj M) ≫
          (derivedNatIso (shriekCompIso j k)).inv.app (DerivedCategory.Plus.ι.obj M) := by
    intro U P X j _ k _ M
    exact congrArg (fun t ↦ t.app M)
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
        (X := pullPlus (shriek j) ⋙ pullPlus (shriek k)) (Y := pullPlus (shriek (j ≫ k)))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          (derivedNatIso (shriekCompIso j k) ≪≫ (derivedCompIso (shriek j) (shriek k)).symm)).inv)
  have h1 : DerivedCategory.Plus.ι.map ((pullPlus (smallEtalePullback vX)).map
      ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K)) =
      (smallEtalePullback vX).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j jP).hom.app K)) := rfl
  have h2 : DerivedCategory.Plus.ι.map ((pullPlus (shriek jP')).map
      ((shriekBaseChangePlus hj).hom.app K)) =
      (shriek jP').mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((shriekBaseChangePlus hj).hom.app K)) := rfl
  simp only [Functor.map_comp]
  rw [h1, h2, hσ, hσ, hσ, hc, hc']
  exact derivedSquareIso_paste_vert (shriekCompIso j jP) (shriekCompIso j' jP')
    (shriekCartesianIso j vP vU j' hj) (shriekCartesianIso jP vX vP jP' hP)
    (shriekCartesianIso (j ≫ jP) vX vU (j' ≫ jP') (hj.paste_vert hP))
    (shriekCartesianIso_paste_vert hj hP) (DerivedCategory.Plus.ι.obj K)

end Faisceaux

end WeilConjectures.Etale
end

end
