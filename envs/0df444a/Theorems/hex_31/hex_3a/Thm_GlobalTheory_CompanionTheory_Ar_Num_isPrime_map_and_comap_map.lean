-- Prove2me | Theorems.hex_31.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Num_isPrime_map_and_comap_map
-- name    : GlobalTheory.CompanionTheory.Ar.Num.isPrime_map_and_comap_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:42:33.105333+00:00
-- url     : https://prove2.me/theorems/313a84f0-ce09-5bc5-a11b-c9d85da4a687
-- title:
--   Num: is Prime map and comap map
-- statement:
--   The Num construction uses the is Prime map and comap map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PowerSumsVanishAtPlaces.lean#L130-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PowerSumsVanishAtPlaces.lean#L130-L145

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlaces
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.isPrime_map_and_comap_map {K : Type} {ι : K → Type} {A O : Type} [CommRing A] [CommRing O]
    [Algebra A O] (Mo : Submonoid A) [IsLocalization Mo O] {Wa : Ideal (MRing ι A)} (hWa : Wa.IsPrime)
    (hd : ∀ s ∈ Mo, (C s : MRing ι A) ∉ Wa) :
    (Wa.map (MvPolynomial.map (algebraMap A O) : MRing ι A →+* MRing ι O)).IsPrime ∧
      (Wa.map (MvPolynomial.map (algebraMap A O) : MRing ι A →+* MRing ι O)).comap
        (MvPolynomial.map (algebraMap A O) : MRing ι A →+* MRing ι O) = Wa := by sorry
