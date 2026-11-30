-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_quotient_le_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:54:43.699576+00:00
-- url     : https://prove2.me/submissions/dc21ae7d-f634-4228-b56a-7bbf86e201c5

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_f8.hex_07.Thm_Nikodym_LowerBound_ringKrullDim_mvPolynomial_fin

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    ringKrullDim (MvPolynomial (Fin d) K ⧸ I) ≤ (d : WithBot ℕ∞) :=
  (ringKrullDim_quotient_le I).trans_eq ringKrullDim_mvPolynomial_fin
end Nikodym.LowerBound
