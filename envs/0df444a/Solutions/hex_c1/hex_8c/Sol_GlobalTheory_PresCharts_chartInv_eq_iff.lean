-- Prove2me | solution 1 for GlobalTheory.PresCharts.chartInv_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:13:50.298448+00:00
-- url     : https://prove2.me/submissions/edf98d04-648c-4e3b-8b81-dcf3da341d05

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Theorems.hex_6b.hex_53.Thm_GlobalTheory_PresCharts_chartSec_chartInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PresCharts
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}
namespace GlobalTheory.PresCharts
theorem _root_.solution (P : S.Presents s i) (T : AffOp X₀) (b : S.F.obj T) (c : Γ(X, chartOpen P T)) :
    chartInv P T b = c ↔ (chartSec P T).hom c = b := by
  constructor
  · rintro rfl; exact chartSec_chartInv P T b
  · rintro rfl
    exact (ConcreteCategory.bijective_of_isIso (chartSec P T)).1 (chartSec_chartInv P T _)
end GlobalTheory.PresCharts
