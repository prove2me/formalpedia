-- Prove2me | Theorems.hex_03.hex_28.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_Conj_conj_hermForm__ead15d7bbe6b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_Conj_conj_hermForm__ead15d7bbe6b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:38:45.291101+00:00
-- url     : https://prove2.me/theorems/032841ba-6bcd-5328-bf53-8be02b474a61
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Conj conj herm Form  ead15d7bbe6b: P2 M Global Theory Companion Theory Ar Flat Conj conj herm Form  ead15d7bbe6b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Conj conj herm Form  ead15d7bbe6b construction uses the P2 M Global Theory Companion Theory Ar Flat Conj conj herm Form  ead15d7bbe6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryChartLogPeriodFamily.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryChartLogPeriodFamily.lean#L68-L70

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLogPeriodFamily
import Definitions.hex_e8.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramComplexConjugateStatement
import Definitions.hex_4e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExponentialConjugateStatement
import Definitions.hex_d4.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsConjugateExistsStatement
import Definitions.hex_13.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateRootZeroThird
import Definitions.hex_23.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLogPeriodFamily
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Conj
open GroundTheory.Heights₂.Heights.Regular GlobalTheory.CompanionTheory.Ar.Flat.Link

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_Conj_conj_hermForm__ead15d7bbe6b {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) :
    hermForm (Hm.map (starRingEnd ℂ)) a b = (starRingEnd ℂ) (hermForm Hm (star a) (star b)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«Conj».«conj_hermForm'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_Conj_conj_hermForm__ead15d7bbe6b
