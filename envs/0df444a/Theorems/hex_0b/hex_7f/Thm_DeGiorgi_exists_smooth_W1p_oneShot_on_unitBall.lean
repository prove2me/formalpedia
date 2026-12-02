-- Prove2me | Theorems.hex_0b.hex_7f.Thm_DeGiorgi_exists_smooth_W1p_oneShot_on_unitBall
-- name    : DeGiorgi.exists_smooth_W1p_oneShot_on_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:53:18.130948+00:00
-- url     : https://prove2.me/theorems/0b7f11a6-b388-4bab-8136-57e8efdec4cf
-- title:
--   De Giorgi: exists smooth W1p one Shot on unit Ball
-- statement:
--   One-shot `W^{1,p}` approximation on the unit ball.
--
--   This is the core density statement we want. For every `ε > 0`, there is a
--   globally smooth approximant whose function and weak-gradient errors are all
--   smaller than `ε` on `B(0,1)`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Approximation.lean#L962-L1311
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Approximation.lean#L962-L1311

import Definitions.hex_76.hex_e6.Def_DeGiorgi_UnitBallApproximationCore_Dilation
import Definitions.hex_74.hex_33.Def_DeGiorgi_UnitBallApproximationCore_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.exists_smooth_W1p_oneShot_on_unitBall
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧
      eLpNorm (fun x => ψ x - u x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε ∧
      ∀ i : Fin d,
        eLpNorm
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε := by sorry
