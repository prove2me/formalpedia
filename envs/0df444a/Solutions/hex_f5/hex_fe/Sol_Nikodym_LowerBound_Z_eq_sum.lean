-- Prove2me | solution 1 for Nikodym.LowerBound.Z_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:17:59.476619+00:00
-- url     : https://prove2.me/submissions/51dc9d64-d1b2-44c7-9825-fc23ad47ed59

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hdeg : ∀ i, (g i).natDegree = q) (i : Fin d) :
    Z g i = ∑ k ∈ range (q + 1), (g i).coeff k • X i ^ k := by
  rw [Z, Polynomial.aeval_eq_sum_range, hdeg]
end Nikodym.LowerBound
