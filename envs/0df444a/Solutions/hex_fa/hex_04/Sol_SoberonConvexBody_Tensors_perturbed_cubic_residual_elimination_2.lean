-- Prove2me | solution 2 for SoberonConvexBody.Tensors.perturbed_cubic_residual_elimination
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:40.635735+00:00
-- url     : https://prove2.me/submissions/627ca4e4-635d-4561-b5a6-26f196476150

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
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
        q 3 0 * C (q 0) (q 1) (q 2))  := by
  simp only [SoberonConvexBody.Tensors.A, SoberonConvexBody.Tensors.A0, SoberonConvexBody.Tensors.C, SoberonConvexBody.Tensors.mForm]
  ring

