-- Prove2me | Theorems.hex_2d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_ne_12560e00c990
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_ne_12560e00c990
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:20:38.438967+00:00
-- url     : https://prove2.me/theorems/2d1a8408-7dc6-5604-b6c7-4bcf1426d4eb
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison ins ne 12560e00c990: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison ins ne 12560e00c990
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison ins ne 12560e00c990 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison ins ne 12560e00c990 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L107-L109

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

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_ne_12560e00c990 (t : Fin (NN ι) → ℂ) {k : K} {j : ι k} (h : j ≠ jj k) :
    ins jj t ⟨k, j⟩ = t (eS ι ⟨k, eK jj k ⟨j, h⟩⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«ins_ne» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_ne_12560e00c990
