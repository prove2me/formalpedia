-- Prove2me | solution 1 for BaseChangeColon.PlField.foldr_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:59.306+00:00
-- url     : https://prove2.me/submissions/c1b8aa6f-3d50-427f-aed8-7ccfb0e60e27

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type}
namespace BaseChangeColon.PlField
theorem _root_.solution (c : ℤ) (L : List (K → ℤ)) {f g : (K → ℤ) → ℤ}
    (h : ∀ᶠ m in Filter.atTop, f m = c * g m) :
    ∀ᶠ m in Filter.atTop, L.foldr diffStep f m = c * L.foldr diffStep g m := by
  induction L with
  | nil => simpa using h
  | cons b L ih =>
    have ht : Filter.Tendsto (fun m : K → ℤ => m - b) Filter.atTop Filter.atTop := by
      simpa only [sub_eq_add_neg, id] using
        Filter.tendsto_atTop_add_const_right Filter.atTop (-b) (Filter.tendsto_id (α := K → ℤ))
    filter_upwards [ih, ht.eventually ih] with m h1 h2
    simp only [List.foldr_cons, diffStep]
    rw [h1, h2, mul_sub]
end BaseChangeColon.PlField
