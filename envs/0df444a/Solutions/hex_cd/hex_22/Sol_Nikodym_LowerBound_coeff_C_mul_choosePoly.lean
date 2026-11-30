-- Prove2me | solution 1 for Nikodym.LowerBound.coeff_C_mul_choosePoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:46:40.156129+00:00
-- url     : https://prove2.me/submissions/7451a22a-db06-4901-95cd-12085ca92893

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_20.hex_49.Thm_Nikodym_LowerBound_coeff_choosePoly_self

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (Δ k : ℕ) :
    (C (Δ : ℚ) * choosePoly k).coeff k = (Δ : ℚ) / k.factorial := by
  rw [coeff_C_mul, coeff_choosePoly_self, div_eq_mul_inv]
end Nikodym.LowerBound
