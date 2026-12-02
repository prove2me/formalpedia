-- Prove2me | solution 1 for DeGiorgi.moserExactLeftTransition_eq_one_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:04.197875+00:00
-- url     : https://prove2.me/submissions/ce3af2c6-2855-4d17-a80d-d6a49b20bc3a

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    moserExactLeftTransition ε t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have haux : 1 ≤ 1 + (2 / ε) * t := by
    have : 0 ≤ (2 / ε) * t := by positivity
    linarith
  exact haux
end DeGiorgi
