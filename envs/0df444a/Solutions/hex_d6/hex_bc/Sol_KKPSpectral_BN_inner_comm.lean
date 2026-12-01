-- Prove2me | solution 1 for KKPSpectral.BN.inner_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:47:53.632988+00:00
-- url     : https://prove2.me/submissions/05c2224d-e5d0-4a49-872f-70e6fe539eeb

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
variable [Fintype n]
namespace BN
theorem _root_.solution (B C : Matrix n n ℝ) : inner B C = inner C B := by
  simpa [inner, transpose_mul] using (trace_transpose (Bᵀ * C)).symm
end BN
