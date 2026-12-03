-- Prove2me | solution 1 for GlobalTheory.PullIntegral.sec_ext_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:06:08.164952+00:00
-- url     : https://prove2.me/submissions/1777c607-3799-4c2a-bf31-738f3b7cfd5e

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullIntegral
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.PullIntegral
theorem _root_.solution {X Y Y' : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K] {φ : K → (Y ⟶ X)}
    {ε : K → ℤ} (p : Y' ⟶ Y) (hp : ∀ U, Function.Injective (p.app U).hom) {s s' : LB.Sec (LB.LinComb L φ ε)}
    (h : ∀ y J, Good L y J → sval s (𝟙 _ ≫ p) y J = sval s' (𝟙 _ ≫ p) y J) (j : K → L.ι) : s.f j = s'.f j := by
  refine hp _ (fn_ext fun y hy => ?_)
  choose I hI using fun χ : Y' ⟶ X => exists_chart hL (χ y)
  have hy' : (𝟙 Y' ≫ p) y ∈ LB.wchart L φ j := hy
  refine (gs_pull (𝟙 _) p y _ hy _).trans (Eq.trans ?_ (gs_pull (𝟙 _) p y _ hy _).symm)
  exact (sec_trans s _ y hy' (Good.mem hI φ _)).trans ((congrArg _ (h y I hI)).trans
    (sec_trans s' _ y hy' (Good.mem hI φ _)).symm)
end GlobalTheory.PullIntegral
