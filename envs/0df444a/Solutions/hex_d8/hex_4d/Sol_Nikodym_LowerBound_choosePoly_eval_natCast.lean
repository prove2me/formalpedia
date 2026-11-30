-- Prove2me | solution 1 for Nikodym.LowerBound.choosePoly_eval_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:21:11.672982+00:00
-- url     : https://prove2.me/submissions/61c370b4-5175-4990-b649-53f180b08d7d

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (d t : ℕ) :
    (choosePoly d).eval (t : ℚ) = ((t + d).choose d : ℚ) := by
  have h : ((t + 1).ascFactorial d : ℚ) = (d.factorial : ℚ) * ((t + d).choose d : ℚ) := by
    exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose t d
  rw [choosePoly, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one, ← Nat.cast_one,
    ← Nat.cast_add, ascPochhammer_nat_eq_natCast_ascFactorial, h, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr d.factorial_ne_zero), one_mul]
end Nikodym.LowerBound
