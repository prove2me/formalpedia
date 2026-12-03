-- Prove2me | Theorems.hex_1f.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_divCycle_support_finite
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3.divCycle_support_finite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T03:48:24.862388+00:00
-- url     : https://prove2.me/theorems/1f060625-58af-5f0f-b883-db1492b67e4e
-- title:
--   Places Flag M3: div Cycle support finite
-- statement:
--   The Places Flag M3 construction uses the div Cycle support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagM3PadicGlobal.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagM3PadicGlobal.lean#L11-L19

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_cc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamilyStatement
import Definitions.hex_c1.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
import Theorems.hex_96.hex_54.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_divCycle_support_finite_8449e904c3ec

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3

theorem GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3.divCycle_support_finite {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {O : Type} [CommRing O] [IsNoetherianRing O] (P : Ideal (MRing ι O)) (f : MRing ι O) :
    (Function.support (divCycle P f)).Finite := by sorry
