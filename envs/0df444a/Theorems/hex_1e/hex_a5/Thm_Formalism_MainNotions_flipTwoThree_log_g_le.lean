-- Prove2me | Theorems.hex_1e.hex_a5.Thm_Formalism_MainNotions_flipTwoThree_log_g_le
-- name    : Formalism.MainNotions.flipTwoThree.log_g_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:06.509318+00:00
-- url     : https://prove2.me/theorems/1ea589b3-7a1c-5b05-be0f-a7bafc2d2636
-- title:
--   flip Two Three: log g le
-- statement:
--   The flip Two Three construction uses the log g le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L456-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L456-L470

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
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
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.log_g_le {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (i : Fin 2) :
    0 < (D.host.g i : ℝ) ∧ Real.log (D.host.g i : ℝ) ≤ (P.CYL + 1) * L.sc.L := by sorry
