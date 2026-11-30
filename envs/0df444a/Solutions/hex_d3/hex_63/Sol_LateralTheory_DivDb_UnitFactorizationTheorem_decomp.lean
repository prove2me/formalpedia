-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:19.281257+00:00
-- url     : https://prove2.me/submissions/8adb3de0-5c7e-4a31-a260-c2cdd8671bb7

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_a2.hex_1c.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_sum_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (a : Mat C N) : a = ∑ i, ∑ j, p i * a * p j := by
  conv_lhs => rw [← one_mul a, ← mul_one (1 * a), ← sum_p hp]
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
end LateralTheory.DivDb.UnitFactorizationTheorem
