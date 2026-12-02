-- Prove2me | Theorems.hex_2b.hex_79.Thm_DeGiorgi_deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPart
-- name    : DeGiorgi.deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:23:45.603088+00:00
-- url     : https://prove2.me/theorems/2b793d84-189a-55ea-9238-42d4a48d70bc
-- title:
--   De Giorgi: de Giorgi Cutoff Test mem W01p on ball of ball Pos Part
-- statement:
--   Ball version of generalized cutoff admissibility. This avoids any
--   dependence on the legacy `Cutoff` structure.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L195-L218
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L195-L218

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {s Cη : ℝ}
    (_hs : 0 < s)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (k : ℝ)
    (hposBall :
      ∀ {v : E → ℝ},
        MemW1pWitness 2 v (Metric.ball x₀ s) →
          MemW1pWitness 2 (fun x => max (v x) 0) (Metric.ball x₀ s)) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) := by sorry
