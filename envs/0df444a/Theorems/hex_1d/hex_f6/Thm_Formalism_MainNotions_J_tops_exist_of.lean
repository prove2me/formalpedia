-- Prove2me | Theorems.hex_1d.hex_f6.Thm_Formalism_MainNotions_J_tops_exist_of
-- name    : Formalism.MainNotions.J.tops_exist_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:58:11.825232+00:00
-- url     : https://prove2.me/theorems/1df6f57a-e8ba-52eb-bfc9-92fb98c17f6a
-- title:
--   J: tops exist of
-- statement:
--   The J construction uses the tops exist of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean#L60-L70

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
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
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.tops_exist_of (X : Inst D L) (Cb : ℝ) (h6 : UnusedSlot33.Conclusion6 D L.sc) (h16 : 16 ≤ L.sc.delta1 * D.R.n)
    (h32 : BadProb X Cb) : ∃ T : Finset (HH D), TopsOK X Cb T := by sorry
