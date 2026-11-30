-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_ringKrullDim_quotient_add_one_le_of_lt__bbe7f1c91af0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:38:27.338667+00:00
-- url     : https://prove2.me/submissions/8e8cf429-601d-4d17-a4af-5e64c23d7c19

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_34.hex_00.Thm_Nikodym_LowerBound_ringKrullDim_quotient_add_one_le_of_lt

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin d) K)} (h : I < J) :
    ringKrullDim (MvPolynomial (Fin d) K ⧸ J) + 1 ≤ ringKrullDim (MvPolynomial (Fin d) K ⧸ I) :=
  ringKrullDim_quotient_add_one_le_of_lt h
end Nikodym.LowerBound
