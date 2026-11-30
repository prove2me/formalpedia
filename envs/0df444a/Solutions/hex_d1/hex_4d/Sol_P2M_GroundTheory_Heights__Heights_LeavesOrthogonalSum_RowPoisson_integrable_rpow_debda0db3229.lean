-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_integrable_rpow_debda0db3229
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:48:49.077206+00:00
-- url     : https://prove2.me/submissions/050192aa-31d7-48c0-9062-77192a47cae3

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform
noncomputable section
open GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
namespace GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
theorem _root_.solution {Y r : ℝ} (hY : 0 < Y) (hr : 1 / 2 < r) :
    Integrable (fun t : ℝ ↦ (t ^ 2 + Y ^ 2) ^ (-r)) := by
  have h1 : Integrable (fun u : ℝ ↦ ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 * r) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; linarith)
  have h2 := (h1.comp_div hY.ne').const_mul ((Y ^ 2) ^ (-r))
  refine h2.congr (ae_of_all _ fun t ↦ ?_)
  show (Y ^ 2) ^ (-r) * (1 + ‖t / Y‖ ^ 2) ^ (-(2 * r) / 2) = (t ^ 2 + Y ^ 2) ^ (-r)
  rw [show -(2 * r) / 2 = -r by ring, Real.norm_eq_abs, sq_abs,
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring
end GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
