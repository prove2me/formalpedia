-- Prove2me | Theorems.hex_3d.hex_96.Thm_GlobalTheory_Mix_mInt_half
-- name    : GlobalTheory.Mix.mInt_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:33:20.746025+00:00
-- url     : https://prove2.me/theorems/3d96b6bb-282f-5b6f-86b5-9b22778c84f4
-- title:
--   Mix: m Int half
-- statement:
--   The Mix construction uses the m Int half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralDdcPairingSymmProjective.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralDdcPairingSymmProjective.lean#L21-L30

import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_21.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothWeightedLineBundleIsometryCalculusStatement
import Definitions.hex_e6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernFormSignedPartMeasureEqOfIsometricProjStatement
import Definitions.hex_bc.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedChernIntegralEqMongeAmpereIntegralCompactStatement
import Definitions.hex_46.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralPullbackGenericallyFiniteStatement
import Definitions.hex_f5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogResolutionProjectiveOfPrincipalisationStatement
import Definitions.hex_b1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralDdcPairingSymmProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
open GlobalTheory GlobalTheory.Mix

theorem GlobalTheory.Mix.mInt_half {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (g : X → ℝ) (hg : Continuous g) :
    mInt A Φ (fun x => g x / 2) = mInt A Φ g / 2 := by sorry
