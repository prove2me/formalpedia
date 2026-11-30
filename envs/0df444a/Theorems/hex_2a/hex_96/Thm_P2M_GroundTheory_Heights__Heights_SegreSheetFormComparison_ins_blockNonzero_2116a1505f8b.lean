-- Prove2me | Theorems.hex_2a.hex_96.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_blockNonzero_2116a1505f8b
-- name    : P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_blockNonzero_2116a1505f8b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:20:24.570419+00:00
-- url     : https://prove2.me/theorems/2a969233-e74e-4203-88d7-f143b73d68a8
-- title:
--   P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison ins block Nonzero 2116a1505f8b: P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison ins block Nonzero 2116a1505f8b
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison ins block Nonzero 2116a1505f8b construction uses the P2 M Ground Theory Heights  Heights Segre Sheet Form Comparison ins block Nonzero 2116a1505f8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreSheetFormCompare.lean#L113-L114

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

theorem P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_blockNonzero_2116a1505f8b (t : Fin (NN ι) → ℂ) : ∀ k, ∃ j, ins jj t ⟨k, j⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreSheetFormComparison».«ins_blockNonzero» := P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_blockNonzero_2116a1505f8b
