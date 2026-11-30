-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_mvPolynomial_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:45:59.348124+00:00
-- url     : https://prove2.me/submissions/ac29b0b8-5fb2-47a3-9ec2-49fb812d0094

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution :
    ringKrullDim (MvPolynomial (Fin d) K) = (d : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing (R := K), ringKrullDim_eq_zero_of_field K,
    zero_add,
    Nat.card_eq_fintype_card, Fintype.card_fin]
end Nikodym.LowerBound
