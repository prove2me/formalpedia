-- Prove2me | solution 1 for DeGiorgi.one_le_moserChi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:41:22.590206+00:00
-- url     : https://prove2.me/submissions/69b9fea9-26d9-4fd1-a8da-a94035f44c05

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Theorems.hex_5a.hex_97.Thm_DeGiorgi_one_lt_moserChi

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) :
    1 ≤ moserChi d :=
  (one_lt_moserChi (d := d) hd).le
end DeGiorgi
