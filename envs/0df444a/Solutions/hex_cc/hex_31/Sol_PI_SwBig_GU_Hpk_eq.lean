-- Prove2me | solution 1 for PI.SwBig.GU.Hpk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:22:22.454064+00:00
-- url     : https://prove2.me/submissions/15456115-de71-49be-8b31-f0ded0e641dd

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_2d.hex_f3.Thm_PI_SwBig_GU_sg_val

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
theorem _root_.solution : Hpk k r = M k r (sn k r) := by
  ext x z
  have := x.isLt; have := z.isLt
  simp only [Hpk, M, Fin.ext_iff, sg_val, sn]
  split_ifs <;> first | rfl | (exfalso; omega)
end PI.SwBig.GU
