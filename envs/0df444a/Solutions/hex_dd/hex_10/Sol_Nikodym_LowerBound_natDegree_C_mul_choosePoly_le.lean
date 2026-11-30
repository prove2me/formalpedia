-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_C_mul_choosePoly_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:42:14.456024+00:00
-- url     : https://prove2.me/submissions/a534cc2c-c7c4-40cf-b5de-28c5dfc77d7c

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_09.hex_12.Thm_Nikodym_LowerBound_natDegree_choosePoly


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (Δ k : ℕ) : (C (Δ : ℚ) * choosePoly k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans_eq (natDegree_choosePoly k)
end Nikodym.LowerBound
