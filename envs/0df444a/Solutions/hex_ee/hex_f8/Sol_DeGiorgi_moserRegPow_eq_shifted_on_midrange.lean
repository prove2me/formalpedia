-- Prove2me | solution 1 for DeGiorgi.moserRegPow_eq_shifted_on_midrange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:10.382883+00:00
-- url     : https://prove2.me/submissions/9fbfa72b-c34a-4bfb-ab6b-138f3c0019ef

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_66.hex_5b.Thm_DeGiorgi_moserSmoothClip_eq_self_on_midrange

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (htN : t ≤ N) :
    moserRegPow ε N p t = (ε + t) ^ (p / 2) - ε ^ (p / 2) := by
  rw [moserRegPow, moserSmoothClip_eq_self_on_midrange (ε := ε) (N := N) hε hεt htN]
end DeGiorgi
