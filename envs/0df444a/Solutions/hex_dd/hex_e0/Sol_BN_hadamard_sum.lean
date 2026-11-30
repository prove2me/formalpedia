-- Prove2me | solution 1 for BN.hadamard_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:43:06.049131+00:00
-- url     : https://prove2.me/submissions/99f4dbd8-4f67-443c-be22-a8c4bb1e5cfa

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℝ)
    (Y : Matrix m n ℝ) : (∑ i ∈ s, f i) ⊙ Y = ∑ i ∈ s, f i ⊙ Y := by
  ext i j
  simp [hadamard_apply, Matrix.sum_apply, Finset.sum_mul]
end BN
