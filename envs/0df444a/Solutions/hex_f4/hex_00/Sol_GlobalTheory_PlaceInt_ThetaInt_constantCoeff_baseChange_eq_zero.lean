-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ThetaInt.constantCoeff_baseChange_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:03:59.214549+00:00
-- url     : https://prove2.me/submissions/dfcbf00c-0a3f-4114-a848-0431cb8ce559

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ThetaInt
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
omit [Algebra ℚ K]
namespace GlobalTheory.PlaceInt.ThetaInt
theorem _root_.solution {n : ℕ} {b : Pt V n d} (hb : GP b) : GP (mp K b) := by
  intro i
  show constantCoeff (MvPowerSeries.map (algebraMap V K) (b i)) = 0
  rw [MvPowerSeries.constantCoeff_map, hb i, map_zero]
end GlobalTheory.PlaceInt.ThetaInt
