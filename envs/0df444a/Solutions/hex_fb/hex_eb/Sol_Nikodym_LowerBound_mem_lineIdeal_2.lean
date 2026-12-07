-- Prove2me | solution 2 for Nikodym.LowerBound.mem_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:18.438774+00:00
-- url     : https://prove2.me/submissions/449795ed-4e7a-4c73-ad57-8162f208f393

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}
theorem solution {f : MvPolynomial (Fin d) K} : f ∈ lineIdeal b v ↔ lineRes b v f = 0 := by 
  first | exact Iff.rfl | rfl | simp
