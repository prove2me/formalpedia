-- Prove2me | solution 1 for GlobalTheory.PowerEqOneClose.norm_pow_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:06:15.425024+00:00
-- url     : https://prove2.me/submissions/fe1516c3-ca4d-41bf-b162-56f3e99410ef

import Mathlib
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfPowEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.PowerEqOneClose
namespace GlobalTheory.PowerEqOneClose
theorem _root_.solution {K : Type u_1} [NormedField K] [IsUltrametricDist K] (u : K)
    (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : u ^ (n + 1) - 1 = (u ^ n - 1) * u + (u - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans ih
end GlobalTheory.PowerEqOneClose
