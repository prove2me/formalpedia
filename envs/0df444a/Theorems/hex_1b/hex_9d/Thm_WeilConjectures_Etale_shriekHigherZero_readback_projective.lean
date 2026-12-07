-- Prove2me | Theorems.hex_1b.hex_9d.Thm_WeilConjectures_Etale_shriekHigherZero_readback_projective
-- name    : WeilConjectures.Etale.shriekHigherZero_readback_projective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:43.726935+00:00
-- url     : https://prove2.me/theorems/1b9d1760-4b1b-50a3-86d6-f589a269c41d
-- title:
--   Degree-zero reading of $R(r\circ i)_!$ for a finite model (projective composition case)
-- statement:
--   For an open immersion $i:U\to M$, a finite morphism $r:M\to Y$ and an abelian sheaf $\Lambda$ on $U_{\text{ét}}$, the isomorphism $R^0(r\circ i)_!\Lambda\cong R^0r_*(i_!\Lambda)$ followed by $R^0r_*\cong r_*$ is the degree-zero homology of the derived pushforward of the exactness isomorphisms of $i_!$ and $r_*$, read through the identification of $H^0$ of a single complex.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Degree-zero reading of the Leray projective composition isomorphism with finite middle step”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.3, 5.1.4 and 5.1.8 (a), pp. 214–219, and Definition 6.1.2, p. 259. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_43.hex_ba.Def_WeilConjectures_Etale_O3A413CTDefs

attribute [local instance] WeilConjectures.Etale.c13tShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.shriekHigherZero_readback_projective {U M Y : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (Λ : SmallEtaleAbelianSheaf U) :
    (shriekHigherNatIso i r (2 * 0)).hom.app Λ ≫ (higherDirectImageZeroIso r).hom.app ((shriek i).obj Λ) =
      (Hp _ ((2 * 0 : ℕ) : ℤ)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (sH ((2 * 0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
        ((smallEtalePushforward r).obj ((shriek i).obj Λ)) := by sorry
