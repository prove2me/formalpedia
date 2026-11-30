-- Prove2me | solution 1 for PI.SwBig.GU.supp_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:48:30.150993+00:00
-- url     : https://prove2.me/submissions/35b23e1c-d3b9-4782-b797-9564945e4e76

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_d6.hex_09.Thm_PI_SwBig_GU_lv_sg
import Theorems.hex_c0.hex_c2.Thm_PI_SwBig_GU_lv_le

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
theorem _root_.solution (f : Fin (2 * r + k + 1) → ℂ) : Supp (M k r f) (fun a b => a + b = 2 * r) := by
  intro x y h
  simp only [M] at h
  split_ifs at h with hx
  · subst hx; have := lv_sg (k := k) (r := r) y; have := lv_le (k := k) (r := r) y; omega
  · exact absurd rfl h
end PI.SwBig.GU
