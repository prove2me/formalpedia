-- Prove2me | Theorems.hex_43.hex_95.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_norm_nrm_le_88e091b06370
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_norm_nrm_le_88e091b06370
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:54.737324+00:00
-- url     : https://prove2.me/theorems/4395db78-76cc-5659-9239-f2194d36a99f
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison norm nrm le 88e091b06370: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison norm nrm le 88e091b06370
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison norm nrm le 88e091b06370 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison norm nrm le 88e091b06370 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L162-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L162-L166

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_norm_nrm_le_88e091b06370 (w : (Σ k, ι k) → ℂ) (hmax : ∀ k j, ‖w ⟨k, j⟩‖ ≤ ‖w ⟨k, jj k⟩‖) :
    ‖nrm jj w‖ ≤ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«norm_nrm_le» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_norm_nrm_le_88e091b06370
