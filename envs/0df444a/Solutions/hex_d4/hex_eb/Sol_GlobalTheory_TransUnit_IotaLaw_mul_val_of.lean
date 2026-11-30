-- Prove2me | solution 1 for GlobalTheory.TransUnit.IotaLaw.mul_val_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:44:34.55495+00:00
-- url     : https://prove2.me/submissions/7af199a5-f276-48d4-87dd-b0668d7da820

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartials
import Theorems.hex_81.hex_4f.Thm_GlobalTheory_TransUnit_Sm_mul_val
import Theorems.hex_97.hex_f6.Thm_GlobalTheory_TransUnit_evA_eq_ev
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.IotaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O} {n : ℕ}
namespace GlobalTheory.TransUnit.IotaLaw
theorem _root_.solution (x y : Sm B n) (hx : GP x.1) (hy : GP y.1) : (x * y).1 = addOf B.G.F x.1 y.1 := by
  rw [Sm.mul_val]
  funext i
  show evV ![x.1, y.1] (B.G.F i) = ev ![x.1, y.1] (B.G.F i)
  rw [← smallPointsSubstitutionAlgHom_two_points, evA_eq_ev]
  · congr 1
    funext j
    fin_cases j <;> rfl
  · intro j k
    fin_cases j
    exacts [hx k, hy k]
end GlobalTheory.TransUnit.IotaLaw
