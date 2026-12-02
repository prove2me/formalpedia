-- Prove2me | Theorems.hex_1a.hex_61.Thm_DeGiorgi_caccioppoli_weighted_on_ball_of_posPartApprox
-- name    : DeGiorgi.caccioppoli_weighted_on_ball_of_posPartApprox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:24:19.03796+00:00
-- url     : https://prove2.me/theorems/1a612efc-fc0e-5cd6-9e44-45975aa83878
-- title:
--   De Giorgi: caccioppoli weighted on ball of pos Part Approx
-- statement:
--   Ball-specialized weighted Caccioppoli inequality with the truncation witness
--   constructed from the concrete Chapter 02 positive-part API.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L667-L714
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L667-L714

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.caccioppoli_weighted_on_ball_of_posPartApprox
    {u η : E → ℝ} {x₀ : E} {s Cη k : ℝ}
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hs : 0 < s)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (happroxBallShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - k)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0)))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∫ x in Metric.ball x₀ s, η x ^ 2 * ‖(positivePartSub_memW1pWitness_on_ball
        hs hu k happroxBallShift).weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A *
        ∫ x in Metric.ball x₀ s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by sorry
