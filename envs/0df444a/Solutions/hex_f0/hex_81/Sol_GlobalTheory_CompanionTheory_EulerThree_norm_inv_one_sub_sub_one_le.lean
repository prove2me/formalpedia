-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.norm_inv_one_sub_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:48.007138+00:00
-- url     : https://prove2.me/submissions/ef44b230-7e68-4a73-98d4-f0e6568858cc

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Theorems.hex_5e.hex_24.Thm_GlobalTheory_CompanionTheory_EulerThree_one_sub_ne_zero_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree
theorem _root_.solution {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    ‖(1 - x)⁻¹ - 1‖ ≤ 2 * ‖x‖ := by
  have hne := one_sub_ne_zero_of_le hx
  have hlow : 1 / 2 ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one] at this
    linarith
  have e : (1 - x)⁻¹ - 1 = x * (1 - x)⁻¹ := by
    field_simp
    ring
  rw [e, norm_mul, norm_inv]
  have hinv : ‖1 - x‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith [norm_nonneg x]
end GlobalTheory.CompanionTheory.EulerThree
