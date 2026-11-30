-- Prove2me | Theorems.hex_02.hex_94.Thm_RSGPaper_QuarticNumericAuxCorrect_auxiliary_mask
-- name    : RSGPaper.QuarticNumericAuxCorrect.auxiliary_mask
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:25:55.108538+00:00
-- url     : https://prove2.me/theorems/029499f0-9467-5bf0-9e6b-4abd1754cc14
-- title:
--   Binary mask for the auxiliary slope
-- statement:
--   For an admissible auxiliary pair and sufficient storage, the executable mask equals the binary code of the coefficient vector of the typed auxiliary slope.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericAuxCorrect.auxiliary_mask :
∀ (x : RSGPaper.QuarticNumericDirections.Config),
  RSGPaper.QuarticNumericNativeCorrect.Room x →
    2 ^ (x.2.1 + 1) ≤ List.length x.1 →
      ∀ (u l : RSGPaper.QuarticLiteralDirection.Data x.2.1)
        (ann : RSGPaper.QuarticAuxJoint.Ann u (RSGPaper.CubicGauge.dotLinear l)),
        RSGPaper.QuarticNumericCouplers.auxiliaryMask (x, RSGPaper.QuarticNumericModel.prepared (x.1, x.2.1))
            (RSGPaper.ChartNumericInput.vectorCode u) (RSGPaper.ChartNumericInput.vectorCode l) =
          RSGPaper.ChartNumericInput.vectorCode
            (RSGPaper.QuarticNumericAuxCorrect.rowCoefficients x.2.1
              (RSGPaper.QuarticAuxSlope.slope (RSGPaper.QuarticAuxJoint.model x.2.1) u (RSGPaper.CubicGauge.dotLinear l)
                ann)) := by sorry
