-- Prove2me | Theorems.hex_18.hex_97.Thm_Formalism_MainNotions_GlobalTheoryTheory_jntF_one_lt
-- name    : Formalism.MainNotions.GlobalTheoryTheory.jntF_one_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:49.7049+00:00
-- url     : https://prove2.me/theorems/18978c19-f19a-5002-be48-430e0830a1aa
-- title:
--   Global Theory Theory: jnt F one lt
-- statement:
--   The Global Theory Theory construction uses the jnt F one lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L9-L10

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.jntF_one_lt (a : ℝ) : (1 : ℝ) < max 2 (a + 1) := by sorry
