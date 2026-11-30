-- Prove2me | solution 1 for SoberonConvexBody.support_perturbation_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:44:43.644651+00:00
-- url     : https://prove2.me/submissions/efcc2915-2e15-47c4-9f4b-12668ae10270

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    {u : E4} (hu : ‖u‖ = 1) :
    |(eps / 4) * angularPerturbation tau u| ≤ |eps| * M / 4 := by
  rw [abs_mul, abs_div, show |(4 : ℝ)| = 4 by norm_num]
  have h := hbound u hu
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg eps)]
end SoberonConvexBody
