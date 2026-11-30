-- Prove2me | solution 1 for Nikodym.LowerBound.gridPoly_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:56.994253+00:00
-- url     : https://prove2.me/submissions/6ae4edd1-4982-4b52-9183-c6eda05fffdb

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}
variable {F}
namespace Nikodym.LowerBound
theorem _root_.solution (a : F) : (gridPoly F K).eval (algebraMap F K a) = 0 := by
  rw [gridPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
end Nikodym.LowerBound
