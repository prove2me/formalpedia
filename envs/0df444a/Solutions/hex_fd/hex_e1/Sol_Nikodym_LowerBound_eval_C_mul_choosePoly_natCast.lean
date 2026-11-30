-- Prove2me | solution 1 for Nikodym.LowerBound.eval_C_mul_choosePoly_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:41:52.037502+00:00
-- url     : https://prove2.me/submissions/e62a268c-8c8c-40cd-9055-afaee4914b03

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_d8.hex_4d.Thm_Nikodym_LowerBound_choosePoly_eval_natCast


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (Δ k t : ℕ) :
    (C (Δ : ℚ) * choosePoly k).eval (t : ℚ) = ((Δ * (t + k).choose k : ℕ) : ℚ) := by
  rw [eval_mul, eval_C, choosePoly_eval_natCast, Nat.cast_mul]
end Nikodym.LowerBound
