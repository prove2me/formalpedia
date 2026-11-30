-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.zp_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:17:24.506134+00:00
-- url     : https://prove2.me/submissions/57417d63-d4d1-4e12-9320-34ae0ee89acc

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Theorems.hex_0c.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_irreducible_p
import Theorems.hex_cf.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_isModelOver_extTo
import Theorems.hex_69.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_isVert_map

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
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι ℤ)) (D : ℕ), IsArithVar P (D + 1) → ∀ p : Nat.Primes, Irreducible (((p : ℕ) : ZP p)) ∧ IsModelOver (extTo (ZP p) P) D ∧ ∀ (σ : Type) (S : Finset Nat.Primes) (T : LocPair ι ℤ σ), T.IsVertOff P S → (T.map (Int.castRingHom (ZP p))).IsVert (extTo (ZP p) P) ((p : ℕ) : ZP p) := by
  intro K _ _ ι _ P D h p
  exact ⟨ZpModel.irreducible_p p, ZpModel.isModelOver_extTo p h, fun σ S T hT =>
    ZpModel.isVert_map p h.2.1.1 h.2.2.1 hT⟩
end GlobalTheory.CompanionTheory.Ar.Num
