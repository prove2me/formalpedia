-- Prove2me | solution 1 for PI.SwBig.GU.M_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:45:52.598406+00:00
-- url     : https://prove2.me/submissions/752e87df-0276-408c-ba88-e66c80c99db6

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_9c.hex_dd.Thm_PI_SwBig_GU_sg_sg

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
theorem _root_.solution (f : Fin (2 * r + k + 1) → ℂ) (A : Mat k r) (x y : Fin (2 * r + k + 1)) :
    (M k r f * A) x y = f (sg k r x) * A (sg k r x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (sg k r x)]
  · simp [M, sg_sg]
  · intro z _ hz
    have : x ≠ sg k r z := by rintro rfl; exact hz (sg_sg z).symm
    simp [M, this]
  · intro h; exact absurd (Finset.mem_univ _) h
end PI.SwBig.GU
