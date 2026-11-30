-- Prove2me | solution 1 for Nikodym.LowerBound.leadingCoeff_choosePoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:54:13.630627+00:00
-- url     : https://prove2.me/submissions/dd45d5c1-bee5-49fc-8d1f-c4f417957122

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (d : ℕ) :
    (choosePoly d).leadingCoeff = (d.factorial : ℚ)⁻¹ := by
  rw [choosePoly, leadingCoeff_mul, leadingCoeff_C, ← C_1,
    leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero), leadingCoeff_X_add_C,
    one_pow, mul_one, (monic_ascPochhammer ℚ d).leadingCoeff, mul_one]
end Nikodym.LowerBound
