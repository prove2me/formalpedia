-- Prove2me | solution 1 for Nikodym.LowerBound.degree_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:47:50.053128+00:00
-- url     : https://prove2.me/submissions/dc4d25a7-7ffd-4bd3-9c36-92e663b31c37

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_09.hex_12.Thm_Nikodym_LowerBound_natDegree_choosePoly
import Theorems.hex_e4.hex_f6.Thm_Nikodym_LowerBound_leadingCoeff_choosePoly
import Theorems.hex_6b.hex_f7.Thm_Nikodym_LowerBound_affineHilbertPoly_bot

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution : degree (⊥ : Ideal (MvPolynomial (Fin d) K)) = 1 := by
  rw [degree, affineHilbertPoly_bot, leadingCoeff_choosePoly, natDegree_choosePoly,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr d.factorial_ne_zero), Nat.floor_one]
end Nikodym.LowerBound
