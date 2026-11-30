-- Prove2me | solution 1 for PI.SwBig.GU.lv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:09:20.086138+00:00
-- url     : https://prove2.me/submissions/0f318169-a8ab-4de6-9d8a-096b95eceebc

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}
namespace PI.SwBig.GU
theorem _root_.solution (i : Fin (2 * r + k + 1)) : lv k r i ≤ 2 * r := by
  have := i.isLt; unfold lv; split_ifs <;> omega
end PI.SwBig.GU
