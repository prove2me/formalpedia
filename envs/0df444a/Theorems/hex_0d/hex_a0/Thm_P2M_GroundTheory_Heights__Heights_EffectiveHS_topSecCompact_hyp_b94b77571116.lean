-- Prove2me | Theorems.hex_0d.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_topSecCompact_hyp_b94b77571116
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_topSecCompact_hyp_b94b77571116
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:40.012736+00:00
-- url     : https://prove2.me/theorems/0da0d97d-5ca6-548b-b3d5-1fae6e41d42e
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS top Sec Compact hyp b94b77571116: P2 M Ground Theory Heights  Heights Effective HS top Sec Compact hyp b94b77571116
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS top Sec Compact hyp b94b77571116 construction uses the P2 M Ground Theory Heights  Heights Effective HS top Sec Compact hyp b94b77571116 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L92-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L92-L105

import Mathlib
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open ExtInhabitants

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_topSecCompact_hyp_b94b77571116 : ∃ (F : ℕ → Fin exEmb.A.n → exEmb.U → ℂ) (C : ℝ),
    (∀ n, F n ∈ topSections exEmb.A exEmb.L₂ exEmb.L 2) ∧
    (∀ n, topNormSq exEmb.A (exEmb.wt 2) (F n) ≤ ENNReal.ofReal C) ∧ F 0 ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«topSecCompact_hyp» := P2M_GroundTheory_Heights__Heights_EffectiveHS_topSecCompact_hyp_b94b77571116
