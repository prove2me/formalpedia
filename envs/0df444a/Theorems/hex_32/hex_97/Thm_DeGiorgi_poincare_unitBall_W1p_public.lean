-- Prove2me | Theorems.hex_32.hex_97.Thm_DeGiorgi_poincare_unitBall_W1p_public
-- name    : DeGiorgi.poincare_unitBall_W1p_public
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:32:25.593207+00:00
-- url     : https://prove2.me/theorems/329728bc-9690-5784-9468-0cf4127beeca
-- title:
--   De Giorgi: poincare unit Ball W1p public
-- statement:
--   Unit-ball Poincare estimate packaged for direct reuse.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevPoincare.lean#L471-L480
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevPoincare.lean#L471-L480

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.poincare_unitBall_W1p_public
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
    ENNReal.ofReal (C_poinc_val d) *
      eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by sorry
