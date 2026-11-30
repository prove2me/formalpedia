-- Prove2me | Theorems.hex_12.hex_d4.Thm_Formalism_MainNotions_J_family_four_choice_conditions
-- name    : Formalism.MainNotions.J.family_four_choice_conditions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:17.035929+00:00
-- url     : https://prove2.me/theorems/12d48445-aea8-5e43-b04c-063983197f5b
-- title:
--   J: family four choice conditions
-- statement:
--   The J construction uses the family four choice conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLn.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLn.lean#L11-L13

import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Definitions.hex_59.hex_b0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.family_four_choice_conditions {eps : ℝ} (Fm : FamP eps) (C0 CH : ℝ) (h : ChosenE Fm C0 CH) : LocalQuadraticParts.ChosenLeadingTermsCountFamily Fm := by sorry
