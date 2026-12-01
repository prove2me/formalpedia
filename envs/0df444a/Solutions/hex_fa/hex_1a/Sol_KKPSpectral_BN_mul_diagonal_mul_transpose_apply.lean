-- Prove2me | solution 1 for KKPSpectral.BN.mul_diagonal_mul_transpose_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:48:26.516153+00:00
-- url     : https://prove2.me/submissions/7b61e947-9c76-4205-a16e-44fa1a16b365

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (d : n → ℝ) (a b : n) :
    (U * diagonal d * Uᵀ) a b = ∑ k, d k * U a k * U b k := by
  calc (U * diagonal d * Uᵀ) a b
      = ∑ k, (U * diagonal d) a k * Uᵀ k b := by rw [mul_apply]
    _ = ∑ k, (U a k * d k) * U b k := by simp [mul_diagonal, transpose_apply]
    _ = ∑ k, d k * U a k * U b k :=
        Finset.sum_congr rfl fun _ _ => by ring
end BN
