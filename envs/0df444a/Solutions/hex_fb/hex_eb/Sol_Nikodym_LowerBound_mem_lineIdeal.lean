-- Prove2me | solution 1 for Nikodym.LowerBound.mem_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:23:18.554206+00:00
-- url     : https://prove2.me/submissions/50ba96cf-e1f6-4f53-bafd-cd2dda096f08

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution {f : MvPolynomial (Fin d) K} : f ∈ lineIdeal b v ↔ lineRes b v f = 0 :=
  RingHom.mem_ker
end Nikodym.LowerBound
