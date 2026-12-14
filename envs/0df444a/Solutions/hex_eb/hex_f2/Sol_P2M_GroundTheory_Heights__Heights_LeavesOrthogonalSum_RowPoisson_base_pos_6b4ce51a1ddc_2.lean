-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_base_pos_6b4ce51a1ddc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:31:04.576385+00:00
-- url     : https://prove2.me/submissions/053b1da5-c375-49b1-904a-5f1d2aca108f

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
theorem solution {Y : ℝ} (hY : 0 < Y) (t : ℝ) : 0 < t ^ 2 + Y ^ 2 := by
  try intros
  first
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
