-- Prove2me | solution 1 for Formalism.ExponentWindows.aeval_sub_eval_one_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:41:57.351032+00:00
-- url     : https://prove2.me/submissions/2973a650-f0c0-400f-9ae0-ee3e7611fa4e

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_b0.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_AevalApplySubEvalOneMem
import Theorems.hex_7f.hex_ff.Thm_Formalism_ExponentWindows_aeval_apply_sub_eval_one_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
namespace Formalism.ExponentWindows
theorem _root_.solution : KillerShift := by
  intro R M _ _ _ γ U hU P w hw
  exact aeval_apply_sub_eval_one_mem γ U hU w hw P
end Formalism.ExponentWindows
