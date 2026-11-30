-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.kernel_hessian_coefficient_universal_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:37.893258+00:00
-- url     : https://prove2.me/submissions/afecadcf-0605-44a9-ab98-c9821bf9930f

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Theorems.hex_c3.hex_29.Thm_V7_Stage5AboveTwoLower_kernel_hessian_coefficient_lt_five_mul_r0

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    4 * kernelTheta p d * (kernelR0 p d - 1) ≤
      15 * min p (Real.log d) := by
  have hcoeff := kernel_hessian_coefficient_lt_five_mul_r0 hp hd
  by_cases h : p ≤ Real.log d
  · have hr0_le : kernelR0 p d ≤ p := min_le_left _ _
    rw [min_eq_left h]
    nlinarith
  · have hr0_le : kernelR0 p d ≤ 3 * Real.log d := min_le_right _ _
    rw [min_eq_right (le_of_not_ge h)]
    nlinarith
end V7.Stage5AboveTwoLower
