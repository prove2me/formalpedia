-- Prove2me | Theorems.hex_04.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_OrArch_scale_facts
-- name    : GlobalTheory.CompanionTheory.Ar.OrArch.scale_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:49:13.104082+00:00
-- url     : https://prove2.me/theorems/045e037c-72b5-5646-aced-ea75c6674229
-- title:
--   Or Arch: scale facts
-- statement:
--   The Or Arch construction uses the scale facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootTowerUniformHeightBound.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootTowerUniformHeightBound.lean#L25-L44

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Definitions.hex_6c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareFirstStatement
import Definitions.hex_7a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareSecondStatement
import Definitions.hex_74.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginPointCompareStatement
import Definitions.hex_e2.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogHermitianSumBoundedStatement
import Definitions.hex_aa.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBothStatement
import Definitions.hex_79.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBoundStatement
import Definitions.hex_57.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareThirdStatement
import Definitions.hex_de.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsUnitValuesStatement
import Definitions.hex_c1.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootTowerUniformHeightBound
import Theorems.hex_9a.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_scale
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_59.hex_1a.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_scale
import Theorems.hex_80.hex_94.Thm_GlobalTheory_KeyRoot_IsValAt_scale
import Theorems.hex_78.hex_61.Thm_GlobalTheory_KeyRoot_IsVal_scale
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_a5.hex_de.Thm_P2M_GroundTheory_Heights__Heights_YPlusSupSmall_scale_e8aa871c45ea
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrArch

theorem GlobalTheory.CompanionTheory.Ar.OrArch.scale_facts {t₀ : ℝ} (h0 : 0 < t₀) (h1 : t₀ < 1) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ Real.sqrt (1 / Real.log (1 / t₀))) :
    0 < Top.scale s ∧ Top.scale s ≤ t₀ ∧ Real.log (Real.log (1 / Top.scale s)) = 2 * Real.log (1 / s) := by sorry
