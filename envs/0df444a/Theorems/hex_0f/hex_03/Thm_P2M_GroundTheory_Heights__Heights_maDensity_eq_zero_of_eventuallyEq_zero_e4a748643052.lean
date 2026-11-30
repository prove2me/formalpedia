-- Prove2me | Theorems.hex_0f.hex_03.Thm_P2M_GroundTheory_Heights__Heights_maDensity_eq_zero_of_eventuallyEq_zero_e4a748643052
-- name    : P2M_GroundTheory_Heights__Heights_maDensity_eq_zero_of_eventuallyEq_zero_e4a748643052
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:43.601726+00:00
-- url     : https://prove2.me/theorems/0f0329aa-4f78-50ac-bd43-4d799be1ec52
-- title:
--   P2 M Ground Theory Heights  Heights ma Density eq zero of eventually Eq zero e4a748643052: P2 M Ground Theory Heights  Heights ma Density eq zero of eventually Eq zero e4a748643052
-- statement:
--   The P2 M Ground Theory Heights  Heights ma Density eq zero of eventually Eq zero e4a748643052 construction uses the P2 M Ground Theory Heights  Heights ma Density eq zero of eventually Eq zero e4a748643052 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreChartIntegral.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreChartIntegral.lean#L18-L37

import Mathlib
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_d8.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartIntegral
import Definitions.hex_bb.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreCoordGoodProj
import Definitions.hex_e1.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsIntegralProjIndep
import Definitions.hex_5f.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsIntegralSegreChartProj
import Definitions.hex_83.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartIntegral
import Theorems.hex_8f.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodProjExists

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsGoodProj IsSheet ptsIntegral
  ptsIntegralAt sheetDensity fibre maDensity mixedDisc cxHessian pot segre mcPts goodProjExists)

theorem P2M_GroundTheory_Heights__Heights_maDensity_eq_zero_of_eventuallyEq_zero_e4a748643052 {D : ℕ} (φ : Fin (D + 1) → (Fin (D + 1) → ℂ) → ℝ)
    (y : Fin (D + 1) → ℂ) (h : φ 0 =ᶠ[𝓝 y] 0) : maDensity φ y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«maDensity_eq_zero_of_eventuallyEq_zero» := P2M_GroundTheory_Heights__Heights_maDensity_eq_zero_of_eventuallyEq_zero_e4a748643052
