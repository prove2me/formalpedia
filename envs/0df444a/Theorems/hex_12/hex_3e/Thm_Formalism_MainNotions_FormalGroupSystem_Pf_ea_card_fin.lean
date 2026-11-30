-- Prove2me | Theorems.hex_12.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_card_fin
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_card_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:41:53.59663+00:00
-- url     : https://prove2.me/theorems/123e016c-bb31-5418-b784-118a2f87555c
-- title:
--   Pf: ea card fin
-- statement:
--   The Pf construction uses the ea card fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GainOfCapacityLoss.lean#L34-L44

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_card_fin (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun c : Fin N => P c.val).card = ((range N).filter P).card := by sorry
