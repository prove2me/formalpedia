-- Prove2me | Theorems.hex_26.hex_5f.Thm_Formalism_MainNotions_flipTwoThree_antitone_natWeight
-- name    : Formalism.MainNotions.flipTwoThree.antitone_natWeight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:03:58.474393+00:00
-- url     : https://prove2.me/theorems/265f5a2d-fe70-5fe0-8135-440a309e186a
-- title:
--   flip Two Three: antitone nat Weight
-- statement:
--   The flip Two Three construction uses the antitone nat Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L56-L58

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.antitone_natWeight {N : ℕ} (lam : DomWeight N) : Antitone lam.natW := by sorry
