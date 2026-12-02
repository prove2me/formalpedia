-- Prove2me | Theorems.hex_40.hex_50.Thm_DeGiorgi_crossover_average_abs_sub_average_ball_le_grad_lpNorm_two
-- name    : DeGiorgi.crossover_average_abs_sub_average_ball_le_grad_lpNorm_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:24:04.280658+00:00
-- url     : https://prove2.me/theorems/4050c80a-ff79-5e76-92aa-37c83be3f72b
-- title:
--   De Giorgi: crossover average abs sub average ball le grad lp Norm two
-- statement:
--   The De Giorgi construction uses the crossover average abs sub average ball le grad lp Norm two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LocalIntegrability.lean#L661-L706
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LocalIntegrability.lean#L661-L706

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem DeGiorgi.crossover_average_abs_sub_average_ball_le_grad_lpNorm_two
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ R)) :
    ⨍ x in Metric.ball x₀ R,
        |u x - ⨍ y in Metric.ball x₀ R, u y ∂volume| ∂volume ≤
      Cmo * R ^ (1 - (d : ℝ) / 2) *
        MeasureTheory.lpNorm
          (fun x => ‖hw.weakGrad x‖) 2 (volume.restrict (Metric.ball x₀ R)) := by sorry
