-- Prove2me | Theorems.hex_40.hex_f5.Thm_DeGiorgi_integral_sq_halfBall_le_deGiorgiEnergySeq
-- name    : DeGiorgi.integral_sq_halfBall_le_deGiorgiEnergySeq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:43.313173+00:00
-- url     : https://prove2.me/theorems/40f55c24-10c3-53d6-ad73-aae391a78767
-- title:
--   De Giorgi: integral sq half Ball le de Giorgi Energy Seq
-- statement:
--   The De Giorgi construction uses the integral sq half Ball le de Giorgi Energy Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L109-L171
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L109-L171

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.integral_sq_halfBall_le_deGiorgiEnergySeq
    {u : E → ℝ} {x₀ : E} {lamStar : ℝ}
    (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume) :
    ∀ n,
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume ≤
        deGiorgiEnergySeq u x₀ lamStar n := by sorry
