-- Prove2me | Theorems.hex_11.hex_74.Thm_P2M_GroundTheory_Heights__Heights_Targets_LelongChartLimit_proof_e10cacf13092
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LelongChartLimit_proof_e10cacf13092
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:15:29.565757+00:00
-- url     : https://prove2.me/theorems/11749a97-4a5e-5532-80ce-8af227ac6361
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lelong Chart Limit proof e10cacf13092: P2 M Ground Theory Heights  Heights Targets Lelong Chart Limit proof e10cacf13092
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lelong Chart Limit proof e10cacf13092 construction uses the P2 M Ground Theory Heights  Heights Targets Lelong Chart Limit proof e10cacf13092 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLelongChartLimit.lean#L25-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLelongChartLimit.lean#L25-L104

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_76.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAddFirst
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_cc.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LogRegLineTensor
import Definitions.hex_5a.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LelongChartLimit
import Definitions.hex_d8.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartIntegral
import Definitions.hex_31.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartDim
import Definitions.hex_53.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSection
import Definitions.hex_de.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StLelongPolyLimit
import Definitions.hex_a4.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDivisor
import Definitions.hex_13.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLelongChartLimit
import Theorems.hex_98.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Inter_DeLeSemiPos_proof_75db1d36597c
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_43.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Inter_PtsAddFirst_proof_3b57906f00c1
import Theorems.hex_c9.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Targets_PoincareLelongLimit_proof_654dc4062f27
import Theorems.hex_e3.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_chartLift_blockNonzero_4a49d0f77c5b
import Theorems.hex_44.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_chart_coord_eq_one_2829753f3694
import Theorems.hex_8f.hex_16.Thm_P2M_GroundTheory_Heights__Heights_contDiff_chartLift_8692f480c9b0
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_19.hex_83.Thm_P2M_GroundTheory_Heights__Heights_segre_chartLift_cde5bc6f2110
import Theorems.hex_e8.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isOpen_blockNonzero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Filter Topology
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsSectionOn ptsIntegral pot segre mcPts
  isOpen_blockNonzero)
open GroundTheory.Heights₂.Heights (segreChartSet segreChartComponents mem_segreChartComponents chartLift
  contDiff_chartLift chartLift_blockNonzero segre_chartLift chart_coord_eq_one)

theorem P2M_GroundTheory_Heights__Heights_Targets_LelongChartLimit_proof_e10cacf13092 (hInt : SegreChartIntegral.Statement) (hDim : SegreChartDim.Statement)
    (hNot : ChartSectionNotMem.Statement) (hLel : LelongPolyLimit.Statement)
    (hDiv : ChartDivisorCompare.Statement) : LelongChartLimit.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LelongChartLimit».«proof» := P2M_GroundTheory_Heights__Heights_Targets_LelongChartLimit_proof_e10cacf13092
