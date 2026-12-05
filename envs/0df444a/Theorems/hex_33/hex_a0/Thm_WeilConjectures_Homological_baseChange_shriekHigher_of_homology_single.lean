-- Prove2me | Theorems.hex_33.hex_a0.Thm_WeilConjectures_Homological_baseChange_shriekHigher_of_homology_single
-- name    : WeilConjectures.Homological.baseChange_shriekHigher_of_homology_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:48.192267+00:00
-- url     : https://prove2.me/theorems/33a057f1-415c-50be-99bf-89ca63e5a66c
-- title:
--   Abstract form of the cohomological reading of a derived base change map
-- statement:
--   Let $P$, $P'$ be additive functors with right derived functors on $D^+$, $V$, $I$, $J$, $J'$, $U_f$ exact functors, $bc:RP\circ V^+\to I^+\circ RP'$ a transformation and $\rho$, $\rho'$ readings of $H^q$ on single complexes. Then $H^q$ of $bc$ at $J(F)[0]$, read through $\rho$, $\rho'$ and the exact comparisons, is given by the stated composite.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso exactPlusHomologyNatIso)
variable {A B C C' D D' : Type*} [Category* A] [Category* B] [Category* C] [Category* C']
  [Category* D] [Category* D'] [Abelian A] [Abelian B] [Abelian C] [Abelian C'] [Abelian D]
  [Abelian D'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory C'] [HasDerivedCategory D] [HasDerivedCategory D']
  [EnoughInjectives C] [EnoughInjectives C']
  (J : A ⥤ C) (J' : B ⥤ C') (Uf : A ⥤ B) (I : C ⥤ C') (P : C ⥤ D) (P' : C' ⥤ D') (V : D ⥤ D')
  [J.Additive] [J'.Additive] [I.Additive] [P.Additive] [P'.Additive] [V.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J']
  [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

theorem WeilConjectures.Homological.baseChange_shriekHigher_of_homology_single
    (bc : P.rightDerivedFunctorPlus ⋙ pullPlus V ⟶ pullPlus I ⋙ P'.rightDerivedFunctorPlus)
    {Hq : C ⥤ D} {Hq' : C' ⥤ D'} (q : ℕ)
    (ρ : DerivedCategory.Plus.singleFunctor C 0 ⋙ P.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D (q : ℤ) ≅ Hq)
    (ρ' : DerivedCategory.Plus.singleFunctor C' 0 ⋙ P'.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D' (q : ℤ) ≅ Hq')
    (b : Hq ⋙ V ⟶ I ⋙ Hq')
    (hb : ∀ G : C, (exactPlusHomologyNatIso V q).inv.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj G)) ≫
        (DerivedCategory.Plus.homologyFunctor D' q).map
          (bc.app ((DerivedCategory.Plus.singleFunctor C 0).obj G) ≫
            P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso I 0).hom.app G)) ≫
          ρ'.hom.app (I.obj G) =
        V.map (ρ.hom.app G) ≫ b.app G)
    (κ : J ⋙ I ≅ Uf ⋙ J') (F : A) :
    V.map ((DerivedCategory.Plus.homologyFunctor D q).map (P.rightDerivedFunctorPlus.map
          ((exactPlusSingleNatIso J 0).hom.app F)) ≫ ρ.hom.app (J.obj F)) ≫
        b.app (J.obj F) ≫ Hq'.map (κ.hom.app F) =
      (exactPlusHomologyNatIso V q).inv.app
          (P.rightDerivedFunctorPlus.obj ((pullPlus J).obj
            ((DerivedCategory.Plus.singleFunctor A 0).obj F))) ≫
        (DerivedCategory.Plus.homologyFunctor D' q).map
          (bc.app ((pullPlus J).obj ((DerivedCategory.Plus.singleFunctor A 0).obj F)) ≫
            P'.rightDerivedFunctorPlus.map
              ((pullPlus I).map ((exactPlusSingleNatIso J 0).hom.app F) ≫
                (exactPlusSingleNatIso I 0).hom.app (J.obj F) ≫
                  (DerivedCategory.Plus.singleFunctor C' 0).map (κ.hom.app F) ≫
                    (exactPlusSingleNatIso J' 0).inv.app (Uf.obj F))) ≫
          (DerivedCategory.Plus.homologyFunctor D' q).map (P'.rightDerivedFunctorPlus.map
            ((exactPlusSingleNatIso J' 0).hom.app (Uf.obj F))) ≫
            ρ'.hom.app (J'.obj (Uf.obj F)) := by sorry
