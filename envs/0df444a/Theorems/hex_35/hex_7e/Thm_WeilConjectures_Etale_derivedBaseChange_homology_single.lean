-- Prove2me | Theorems.hex_35.hex_7e.Thm_WeilConjectures_Etale_derivedBaseChange_homology_single
-- name    : WeilConjectures.Etale.derivedBaseChange_homology_single
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:47.569346+00:00
-- url     : https://prove2.me/theorems/357eff4d-a881-555c-adfb-0e4019d13abd
-- title:
--   Cohomology of the derived base change map is the base change map for higher direct images
-- statement:
--   For a cartesian square of schemes $(g',f',f,g)$, a sheaf $G$ on $Y$ and $n$: through $g^*H^n\cong H^ng^*$, $g'^*(G[0])\cong(g'^*G)[0]$ and $H^n(Rf_*(G[0]))\cong R^nf_*G$, $H^n$ of the derived base change map is the base change map $g^*R^nf_*G\to R^nf'_*g'^*G$ (`higherDirectImageBaseChange`).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological

open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso exactPlusHomologyNatIso rightDerivedPlusReadNatIso higherDirectImageRightDerivedNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

theorem WeilConjectures.Etale.derivedBaseChange_homology_single (h : IsPullback g' f' f g)
    (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    (exactPlusHomologyNatIso (smallEtalePullback g) n).inv.app
          ((smallEtalePushforward f).rightDerivedFunctorPlus.obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) ≫
        (DerivedCategory.Plus.homologyFunctor _ n).map
          ((derivedBaseChange h.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj G) ≫
            (smallEtalePushforward f').rightDerivedFunctorPlus.map
              ((exactPlusSingleNatIso (smallEtalePullback g') 0).hom.app G)) ≫
          (rightDerivedPlusReadNatIso (smallEtalePushforward f') n).hom.app
              ((smallEtalePullback g').obj G) ≫
            (higherDirectImageRightDerivedNatIso f' n).inv.app ((smallEtalePullback g').obj G) =
      (smallEtalePullback g).map
          ((rightDerivedPlusReadNatIso (smallEtalePushforward f) n).hom.app G ≫
            (higherDirectImageRightDerivedNatIso f n).inv.app G) ≫
        higherDirectImageBaseChange h n G := by sorry
