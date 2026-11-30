-- Prove2me | Theorems.hex_22.hex_82.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_exp_neg_wt_d9f653537470
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_exp_neg_wt_d9f653537470
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:51.211569+00:00
-- url     : https://prove2.me/theorems/228265b5-808c-551d-8d8c-3b4e812480e8
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants exp neg wt d9f653537470: P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants exp neg wt d9f653537470
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants exp neg wt d9f653537470 construction uses the P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants exp neg wt d9f653537470 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L30-L39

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
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_exp_neg_wt_d9f653537470 (m : ℕ) (y : Fin 1 → ℂ) :
    Real.exp (-exEmb.wt m c0 y) = ((1 + ‖y 0‖ ^ 2) ^ m)⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtInhabitants».«exp_neg_wt» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_exp_neg_wt_d9f653537470
