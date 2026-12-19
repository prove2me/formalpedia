-- Prove2me | Theorems.hex_01.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_CkLinePow_map_zsmul_append
-- name    : GlobalTheory.CompanionTheory.Ar.CkLinePow.map_zsmul_append
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T04:21:16.553662+00:00
-- url     : https://prove2.me/theorems/01ca63e3-42e9-5a68-8959-13baf5f78ba8
-- title:
--   Ck Line Pow: map zsmul append
-- statement:
--   The Ck Line Pow construction uses the map zsmul append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleChartGenericComparison.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleChartGenericComparison.lean#L24-L32

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_9e.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegreeStatement
import Definitions.hex_dd.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MonomialRatioIntegralModelStatement
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_84.hex_69.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleChartGenericComparison
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CkLinePow
variable {K : Type*} {σ : Type*}

theorem GlobalTheory.CompanionTheory.Ar.CkLinePow.map_zsmul_append {A : List (K → ℤ) → ℤ} (hp : PermInv A) (hA : HeadAdd A) (m : ℤ)
    (l r : List (K → ℤ)) : A (l.map (m • ·) ++ r) = m ^ l.length * A (l ++ r) := by sorry
