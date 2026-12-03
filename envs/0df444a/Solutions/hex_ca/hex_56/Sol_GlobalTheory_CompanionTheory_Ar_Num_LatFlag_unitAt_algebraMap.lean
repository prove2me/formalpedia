-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.unitAt_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:43:19.389731+00:00
-- url     : https://prove2.me/submissions/3cc9f7a8-70ed-49b1-9f06-592ab6dd8191

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {q : Cpt ξ}
    {O : Type} [CommRing O] [Algebra O Ω] (hO : ∀ o : O, algebraMap O Ω o ∈ regAt ξ q) {u : O} (hu : IsUnit u) :
    unitAt ξ q (algebraMap O Ω u) := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨(v.isUnit.map (algebraMap O Ω)).ne_zero, hO _, ?_⟩
  have : (algebraMap O Ω (v : O))⁻¹ = algebraMap O Ω ((v⁻¹ : Oˣ) : O) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, Units.mul_inv, map_one]
  rw [this]
  exact hO _
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
