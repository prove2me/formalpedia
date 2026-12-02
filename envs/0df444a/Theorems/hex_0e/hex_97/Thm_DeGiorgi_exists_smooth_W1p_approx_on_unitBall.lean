-- Prove2me | Theorems.hex_0e.hex_97.Thm_DeGiorgi_exists_smooth_W1p_approx_on_unitBall
-- name    : DeGiorgi.exists_smooth_W1p_approx_on_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:51:15.228433+00:00
-- url     : https://prove2.me/theorems/0e977e3f-9620-55ae-abd1-8aef2aae2a18
-- title:
--   De Giorgi: exists smooth W1p approx on unit Ball
-- statement:
--   Sequence form of full `W^{1,p}` smooth approximation on the unit ball.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Approximation.lean#L1314-L1373
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Approximation.lean#L1314-L1373

import Definitions.hex_76.hex_e6.Def_DeGiorgi_UnitBallApproximationCore_Dilation
import Definitions.hex_74.hex_33.Def_DeGiorgi_UnitBallApproximationCore_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.exists_smooth_W1p_approx_on_unitBall
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n => eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
          atTop (nhds 0)) := by sorry
