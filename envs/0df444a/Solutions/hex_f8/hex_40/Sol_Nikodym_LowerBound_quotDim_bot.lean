-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:02.903357+00:00
-- url     : https://prove2.me/submissions/d90d2337-36e1-49d8-8504-3ca0963052da

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_f8.hex_07.Thm_Nikodym_LowerBound_ringKrullDim_mvPolynomial_fin
import Theorems.hex_5a.hex_fc.Thm_Nikodym_LowerBound_quotDim_of_ringKrullDim_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution : quotDim (⊥ : Ideal (MvPolynomial (Fin d) K)) = d :=
  quotDim_of_ringKrullDim_eq
    ((ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)).trans ringKrullDim_mvPolynomial_fin)
end Nikodym.LowerBound
