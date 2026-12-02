-- Prove2me | solution 1 for DeGiorgi.moserRadius_succ_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:41:23.171844+00:00
-- url     : https://prove2.me/submissions/51fdf574-d67a-4dba-96ca-0229d86db596

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Theorems.hex_33.hex_d1.Thm_DeGiorgi_moserRadius_gap

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (n : ℕ) :
    moserRadius (n + 1) < moserRadius n := by
  have hgap : 0 < moserRadius n - moserRadius (n + 1) := by
    rw [moserRadius_gap]
    positivity
  linarith
end DeGiorgi
