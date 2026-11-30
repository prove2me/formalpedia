-- Prove2me | Theorems.hex_0a.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutProjection_relDim_anti_ad1c5be78491
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutProjection_relDim_anti_ad1c5be78491
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:53:13.720302+00:00
-- url     : https://prove2.me/theorems/0a984e8d-903f-4eab-abe2-cc8e31823f4a
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Projection rel Dim anti ad1c5be78491: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Projection rel Dim anti ad1c5be78491
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Projection rel Dim anti ad1c5be78491 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Projection rel Dim anti ad1c5be78491 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutProjection.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutProjection.lean#L13-L19

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutLiesOver
import Definitions.hex_4e.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutProjection

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutProjection_relDim_anti_ad1c5be78491 {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} {I J : Ideal (MRing ι F)}
    (hIJ : I ≤ J) : FieldNumbers.relDim J ≤ FieldNumbers.relDim I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutProjection».«relDim_anti» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutProjection_relDim_anti_ad1c5be78491
