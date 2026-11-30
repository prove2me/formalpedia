-- Prove2me | solution 1 for PI.HwUniqW.Hpk_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T05:25:05.466628+00:00
-- url     : https://prove2.me/submissions/92556d56-1f2c-4461-910f-099e6421c58f

import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Theorems.hex_25.hex_47.Thm_PI_HwUniqW_piI_piI
import Theorems.hex_d2.hex_18.Thm_PI_HwUniqW_epsI_piI
import Theorems.hex_e2.hex_4f.Thm_PI_HwUniqW_epsI_mul_self
import Theorems.hex_4f.hex_2f.Thm_PI_HwUniqW_Hpk_apply
import Theorems.hex_c7.hex_1d.Thm_PI_HwUniqW_Hpk_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.HwUniqW
open PI.UpqRep
variable {k r : ℕ}
namespace PI.HwUniqW
theorem _root_.solution : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [Hpk_mul_apply, Hpk_apply, piI_piI, epsI_piI, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp [epsI_mul_self]
  · simp [h, Ne.symm h]
end PI.HwUniqW
