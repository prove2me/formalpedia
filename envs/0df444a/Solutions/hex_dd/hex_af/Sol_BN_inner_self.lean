-- Prove2me | solution 1 for BN.inner_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:23:31.096362+00:00
-- url     : https://prove2.me/submissions/de62fcf0-9319-4fbf-b890-15a775f983ff

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
variable [Fintype n]
namespace BN
theorem _root_.solution (B : Matrix n n ℝ) :
    inner B B = ∑ i, ∑ j, B i j ^ 2 := by
  simp [inner_eq_sum, pow_two]
end BN
