-- Prove2me | solution 1 for Nikodym.LowerBound.le_hilbert_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:25:48.16213+00:00
-- url     : https://prove2.me/submissions/e9b059c8-c210-4ddd-9ec8-3251836cb015

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_97.hex_10.Thm_Nikodym_LowerBound_hilbert_lineIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution {v : Fin d → K} (hv : v ≠ 0) (t : ℕ) :
    t + 1 ≤ hilbert (lineIdeal b v) t :=
  (hilbert_lineIdeal b hv t).ge
end Nikodym.LowerBound
