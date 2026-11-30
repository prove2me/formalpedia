-- Prove2me | solution 1 for PI.SwBig.GU.tv_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:21:50.610926+00:00
-- url     : https://prove2.me/submissions/3986be5e-d659-4eaf-a553-182ad593b416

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
theorem _root_.solution {c : Fin r → ℂ} (hc : ∀ a, c a ≠ 0) (i : Fin (2 * r + k + 1)) : tv k r c i ≠ 0 := by
  unfold tv; split_ifs
  · exact hc _
  · exact one_ne_zero
  · exact inv_ne_zero (star_ne_zero.mpr (hc _))
end PI.SwBig.GU
