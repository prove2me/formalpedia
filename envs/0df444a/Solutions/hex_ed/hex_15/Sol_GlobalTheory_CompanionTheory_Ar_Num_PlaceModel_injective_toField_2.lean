-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Num.PlaceModel.injective_toField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:25:14.491433+00:00
-- url     : https://prove2.me/submissions/64f42ebe-c47b-4c6e-9898-a42b5d982b46

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlace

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O] (m : Ideal A) [m.IsPrime]
  [IsLocalization.AtPrime O m]
include m
namespace GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
theorem _root_.solution [Algebra A Ω] [Algebra O Ω] [IsScalarTower A O Ω]
    (hA : Function.Injective (algebraMap A Ω)) : Function.Injective (algebraMap O Ω) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj m.primeCompl a
  have hs' : a * algebraMap A O s = algebraMap A O x := hs
  have hx : algebraMap A Ω x = 0 := by
    rw [IsScalarTower.algebraMap_apply A O Ω, ← hs', map_mul, ha, zero_mul]
  have hx0 : x = 0 := hA (by rw [hx, map_zero])
  rw [hx0, map_zero] at hs'
  have hu : IsUnit (algebraMap A O s) := IsLocalization.map_units O s
  first
    | exact hu.mul_left_eq_zero.1 hs'
    | exact hu.mul_right_eq_zero.1 hs'
end GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
