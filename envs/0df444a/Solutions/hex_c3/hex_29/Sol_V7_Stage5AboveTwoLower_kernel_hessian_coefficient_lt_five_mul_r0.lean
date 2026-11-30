-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.kernel_hessian_coefficient_lt_five_mul_r0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:42:10.565804+00:00
-- url     : https://prove2.me/submissions/d78ca235-15fe-4f49-aa14-f308dc626d87

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0
import Theorems.hex_68.hex_eb.Thm_V7_Stage5AboveTwoLower_kernelTheta_lt_five_four

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    4 * kernelTheta p d * (kernelR0 p d - 1) < 5 * kernelR0 p d := by
  have hr0 := two_lt_kernelR0 hp hd
  have htheta := kernelTheta_lt_five_four hp hd
  have hmul := mul_lt_mul_of_pos_right htheta (sub_pos.mpr (by linarith : 1 < kernelR0 p d))
  nlinarith
end V7.Stage5AboveTwoLower
