-- Prove2me | solution 1 for Nikodym.LowerBound.lineQuotEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:15:27.048221+00:00
-- url     : https://prove2.me/submissions/a4ca1e44-f399-48b5-83e2-200a57ab92e7

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (b : Fin d → K) (hv : v ≠ 0) (f : MvPolynomial (Fin d) K) :
    lineQuotEquiv b hv (Ideal.Quotient.mk (lineIdeal b v) f) = lineRes b v f :=
  rfl
end Nikodym.LowerBound
