-- Prove2me | solution 1 for SoberonConvexBody.Tensors.four_term_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:01.659152+00:00
-- url     : https://prove2.me/submissions/b0023810-1de3-4c13-844c-36754e7d1dc2

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (a b c d : Real) :
    (a + b + c + d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  nlinarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]
end SoberonConvexBody.Tensors
