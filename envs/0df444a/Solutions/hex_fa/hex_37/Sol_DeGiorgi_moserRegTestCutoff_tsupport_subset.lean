-- Prove2me | solution 1 for DeGiorgi.moserRegTestCutoff_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:36.492797+00:00
-- url     : https://prove2.me/submissions/1a66e077-7886-4d02-bf90-0cb09e88b99b

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {ε N p s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (moserRegTestCutoff η u ε N p) ⊆ Metric.ball (0 : E) s := by
  exact (tsupport_mul_subset_left
    (f := η) (g := fun x => η x * moserRegTestPow ε N p (min (max (u x) 0) N))).trans
    hη_sub_ball
end DeGiorgi
