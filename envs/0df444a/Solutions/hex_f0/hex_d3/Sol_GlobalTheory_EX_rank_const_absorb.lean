-- Prove2me | solution 1 for GlobalTheory.EX.rank_const_absorb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:56.47564+00:00
-- url     : https://prove2.me/submissions/281f336b-ddc9-487f-ab6a-990ba694b1cb

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution {x : ℝ} (hx : 1 < x) (hK : (1000 : ℝ) ≤ x ^ ((1 : ℝ) / 1000)) {a b C : ℝ}
    (hC : C ≤ 1000) (hab : a + 1 / 1000 ≤ b) : C * x ^ a ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc C * x ^ a ≤ x ^ ((1 : ℝ) / 1000) * x ^ a :=
        mul_le_mul_of_nonneg_right (hC.trans hK) (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a + 1 / 1000) := by rw [Real.rpow_add hx0, mul_comm]
    _ ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx.le hab
end GlobalTheory.EX
