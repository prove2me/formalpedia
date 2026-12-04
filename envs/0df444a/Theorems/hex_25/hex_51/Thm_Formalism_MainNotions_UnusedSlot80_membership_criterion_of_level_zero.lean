-- Prove2me | Theorems.hex_25.hex_51.Thm_Formalism_MainNotions_UnusedSlot80_membership_criterion_of_level_zero
-- name    : Formalism.MainNotions.UnusedSlot80.membership_criterion_of_level_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:24:35.233689+00:00
-- url     : https://prove2.me/theorems/255134cf-efc7-53de-876a-952907334572
-- title:
--   Unused Slot80: membership criterion of level zero
-- statement:
--   The Unused Slot80 construction uses the membership criterion of level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MembershipCriterionOfLevelZero.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MembershipCriterionOfLevelZero.lean#L47-L54

import Definitions.hex_7d.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritAll
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.UnusedSlot80.membership_criterion_of_level_zero (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h : AdmArcA D HW F Cm) (h0 : SecCrit0L D HW) : SecCritL D HW := by sorry
