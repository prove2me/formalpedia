-- Prove2me | Theorems.hex_42.hex_9c.Thm_DeGiorgi_moserExactRegTestCutoff_memH01_on_ball
-- name    : DeGiorgi.moserExactRegTestCutoff_memH01_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:34.780538+00:00
-- url     : https://prove2.me/theorems/429cb858-8d96-576c-a328-529cbdc7557d
-- title:
--   De Giorgi: moser Exact Reg Test Cutoff mem H01 on ball
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Cutoff mem H01 on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L310-L336
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L310-L336

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestCutoff_memH01_on_ball
    {u η : E → ℝ} {ρ ε N p Cη : ℝ}
    (_hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) ρ) :
    MemH01 (moserExactRegTestCutoff η u ε N p) (Metric.ball (0 : E) ρ) := by sorry
