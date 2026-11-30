-- Prove2me | solution 1 for SoberonConvexBody.angularPerturbation_lipschitzOn_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:03:26.723769+00:00
-- url     : https://prove2.me/submissions/7dee1589-3233-4396-b297-47c4b84976cf

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_05.hex_9c.Thm_SoberonConvexBody_contDiff_angularPerturbation

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution (tau : ℝ) :
    ∃ L : NNReal,
      LipschitzOnWith L (angularPerturbation tau)
        (Metric.closedBall (0 : E4) 1) := by
  have hcd : ContDiffOn ℝ (1 : WithTop ℕ∞) (angularPerturbation tau)
      (Metric.closedBall (0 : E4) 1) :=
    (contDiff_angularPerturbation tau).contDiffOn.of_le le_top
  exact hcd.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (convex_closedBall (0 : E4) 1) (isCompact_closedBall (0 : E4) 1)
end SoberonConvexBody
