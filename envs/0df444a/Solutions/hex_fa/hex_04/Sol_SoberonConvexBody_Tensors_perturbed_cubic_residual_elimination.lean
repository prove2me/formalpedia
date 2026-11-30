-- Prove2me | solution 1 for SoberonConvexBody.Tensors.perturbed_cubic_residual_elimination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:49.60195+00:00
-- url     : https://prove2.me/submissions/a07804a3-1c2b-40e2-8329-6bdacbbbfe62

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution
    (tau : Real) (q : Fin 4 -> E4) :
    3 * q 0 0 * A tau (q 1) (q 2) (q 3) =
      3 * q 1 0 * A tau (q 0) (q 2) (q 3) +
      3 * q 2 0 * A tau (q 0) (q 1) (q 3) +
      3 * q 3 0 * A tau (q 0) (q 1) (q 2) -
      2 * (q 1 0 * q 2 0 * mForm (q 0) (q 3) +
        q 1 0 * q 3 0 * mForm (q 0) (q 2) +
        q 2 0 * q 3 0 * mForm (q 0) (q 1)) +
      3 * tau * (q 0 0 * C (q 1) (q 2) (q 3) -
        q 1 0 * C (q 0) (q 2) (q 3) -
        q 2 0 * C (q 0) (q 1) (q 3) -
        q 3 0 * C (q 0) (q 1) (q 2)) := by
  unfold A A0
  ring
end SoberonConvexBody.Tensors
