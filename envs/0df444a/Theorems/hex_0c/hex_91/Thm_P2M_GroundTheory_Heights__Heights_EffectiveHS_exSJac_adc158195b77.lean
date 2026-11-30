-- Prove2me | Theorems.hex_0c.hex_91.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_exSJac_adc158195b77
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_exSJac_adc158195b77
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:42:29.357743+00:00
-- url     : https://prove2.me/theorems/0c91c96c-f194-490b-bded-71d6948f5c82
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS ex SJac adc158195b77: P2 M Ground Theory Heights  Heights Effective HS ex SJac adc158195b77
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS ex SJac adc158195b77 construction uses the P2 M Ground Theory Heights  Heights Effective HS ex SJac adc158195b77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/Inhabitants.lean#L247-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/Inhabitants.lean#L247-L250

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_exSJac_adc158195b77 (c : Fin (flatAtlas 1).n) (x : Fin 1 → ℂ) :
    sJac (flatAtlas 1) (fun i => lin exE (exC i)) c x = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«exSJac» := P2M_GroundTheory_Heights__Heights_EffectiveHS_exSJac_adc158195b77
