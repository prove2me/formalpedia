-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Num_GeoModel_intNumL_ofFn__5523f08b0475
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:01:45.331063+00:00
-- url     : https://prove2.me/submissions/fcc559a0-3022-47c7-8406-a6e3863ffe62

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_08.hex_57.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralEqGenericIntersectionStatement
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_3b.hex_55.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelGeometricGenericNumber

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.GeoModel
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.GeoModel
theorem _root_.solution {K : Type} [DecidableEq K] {ι : K → Type} (F : Type) [Field F] (Q : Ideal (MRing ι F)) {n : ℕ}
    (b : Fin n → K → ℤ) : intNumL F Q (List.ofFn b) = intNum F Q b := by
  unfold intNumL intNum mixedDiff
  rw [List.ofFn_get]
end GlobalTheory.CompanionTheory.Ar.Num.GeoModel
