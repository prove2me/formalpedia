-- Prove2me | Theorems.hex_2e.hex_74.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_ins_sq_744197c12304
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_ins_sq_744197c12304
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:51.170493+00:00
-- url     : https://prove2.me/theorems/2e743aef-6eb5-4ab0-b8ee-8a5a3539d1ba
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison sum ins sq 744197c12304: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison sum ins sq 744197c12304
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison sum ins sq 744197c12304 construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison sum ins sq 744197c12304 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L149-L158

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

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_ins_sq_744197c12304 (t : Fin (NN ι) → ℂ) (k : K) :
    ∑ j, ‖ins jj t ⟨k, j⟩‖ ^ 2 = 1 + ∑ r, ‖blk ι k t r‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«sum_ins_sq» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_ins_sq_744197c12304
