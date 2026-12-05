-- Prove2me | Theorems.hex_42.hex_4e.Thm_WeilConjectures_Etale_derivedPushComposition_single_zero
-- name    : WeilConjectures.Etale.derivedPushComposition_single_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:34:05.056151+00:00
-- url     : https://prove2.me/theorems/424e0ef5-0d48-574e-8493-0186bb92245a
-- title:
--   Degree-zero reading of the derived composition of a finite pushforward and an arbitrary pushforward
-- statement:
--   Let $b:X\to Y$ be finite, $q:Y\to S$ any morphism and $F$ an abelian étale sheaf on $X$. $H^0$ of the derived composition isomorphism $R(qb)_*\cong Rq_*Rb_*$ (`derivedPushCompositionNatIso`) on $F[0]$, followed by $Rq_*$ of the identification $Rb_*(F[0])\cong(b_*F)[0]$ ($b_*$ is exact), then $\rho_q$ at $b_*F$, equals $\rho_{qb}$ at $F$ followed by the inverse of $(qb)_*\cong q_*b_*$.
--   $\rho_F$ denotes the reading $H^0(R^+F(M[0]))\cong R^0F(M)\cong F(M)$ of a left exact functor in degree $0$ (`rightDerivedPlusReadNatIso`, `rightDerivedZeroIsoSelf`), and $\varepsilon$ the identification of an exact functor with single complexes (`exactPlusSingleNatIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.derivedPushComposition_single_zero {X Y S : Scheme.{0}} (b : X ⟶ Y) [IsFinite b] (q : Y ⟶ S)
    (F : SmallEtaleAbelianSheaf X) :
    (DerivedCategory.Plus.homologyFunctor _ ((0 : ℕ) : ℤ)).map
        ((derivedPushCompositionNatIso b q).hom.app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
          (derivedPush q).map
            ((rightDerivedExactNatIso (smallEtalePushforward b)).hom.app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
              (exactPlusSingleNatIso (smallEtalePushforward b) 0).hom.app F)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward q) 0).hom.app ((smallEtalePushforward b).obj F) ≫
      (smallEtalePushforward q).rightDerivedZeroIsoSelf.hom.app ((smallEtalePushforward b).obj F) =
    (rightDerivedPlusReadNatIso (smallEtalePushforward (b ≫ q)) 0).hom.app F ≫
      (smallEtalePushforward (b ≫ q)).rightDerivedZeroIsoSelf.hom.app F ≫
      (smallEtalePushforwardComp b q).inv.app F := by sorry
