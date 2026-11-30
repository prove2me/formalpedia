-- Prove2me | solution 1 for SoberonConvexBody.Tensors.abs_mixed_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:20.460485+00:00
-- url     : https://prove2.me/submissions/c0fdfd81-3d51-42f2-94cd-6899f29768ca

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (w x y k : Real) (hk : 0 ≤ k) (hw : |w| ≤ k) :
    2 * |w * x * y| ≤ k * (x^2 + y^2) := by
  have hxy : 2 * (|x| * |y|) ≤ x^2 + y^2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have h1 := mul_le_mul_of_nonneg_right hw (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  have h2 := mul_le_mul_of_nonneg_left hxy hk
  rw [abs_mul, abs_mul]
  nlinarith only [h1, h2]
end SoberonConvexBody.Tensors
