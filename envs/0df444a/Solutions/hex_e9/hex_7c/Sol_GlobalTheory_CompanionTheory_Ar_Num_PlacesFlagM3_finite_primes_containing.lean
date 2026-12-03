-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3.finite_primes_containing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T03:49:15.969979+00:00
-- url     : https://prove2.me/submissions/cf51df2b-8b15-4913-bcba-f27959863e37

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_cc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamilyStatement
import Definitions.hex_c1.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Module.Finite ℤ A]
namespace GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
theorem _root_.solution {a : A} (ha : a ≠ 0) :
    Finite {n : Ideal A // n.IsPrime ∧ a ∈ n} := by
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {a})
  refine Set.Finite.to_subtype (hfin.subset ?_)
  rintro n ⟨hn, han⟩
  have hn0 : n ≠ ⊥ := fun h => ha (by simpa [h] using han)
  have hmax := Ring.DimensionLEOne.maximalOfPrime hn0 hn
  refine ⟨⟨hn, (Ideal.span_singleton_le_iff_mem n).2 han⟩, ?_⟩
  rintro q ⟨hq, hqa⟩ hqn
  have hq0 : q ≠ ⊥ := fun h => ha (by
    have : a ∈ q := (Ideal.span_singleton_le_iff_mem q).1 hqa
    simpa [h] using this)
  exact (Ring.DimensionLEOne.maximalOfPrime hq0 hq).eq_of_le hn.ne_top hqn |>.ge
end GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
