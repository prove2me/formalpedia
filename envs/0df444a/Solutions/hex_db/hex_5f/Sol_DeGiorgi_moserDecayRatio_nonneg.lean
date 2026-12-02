-- Prove2me | solution 1 for DeGiorgi.moserDecayRatio_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:40:51.22954+00:00
-- url     : https://prove2.me/submissions/d5a06ed8-4478-4c4b-9058-c5fe89bab28c

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) :
    0 ≤ moserDecayRatio d := by
  have hd_nonneg : 0 ≤ ((d : ℝ) - 2) := by linarith
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  exact div_nonneg hd_nonneg hd_pos.le
end DeGiorgi
