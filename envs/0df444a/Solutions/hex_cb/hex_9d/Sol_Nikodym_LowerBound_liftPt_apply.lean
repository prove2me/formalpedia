-- Prove2me | solution 1 for Nikodym.LowerBound.liftPt_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:14:59.585201+00:00
-- url     : https://prove2.me/submissions/3c4f9b46-3f21-46d9-bd27-8eb47f277c4c

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → F) (i : Fin d) : liftPt (K := K) x i = algebraMap F K (x i) :=
  rfl
end Nikodym.LowerBound
