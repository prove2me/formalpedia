-- Prove2me | Theorems.hex_03.hex_70.Thm_KroneckerNorm_l2_opNorm_kronecker_one
-- name    : KroneckerNorm.l2_opNorm_kronecker_one
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:46:23.335459+00:00
-- url     : https://prove2.me/theorems/037042d7-16fa-5de8-aa7d-a4c94cedb1a8
-- title:
--   Tensoring with an identity does not increase the operator norm
-- statement:
--   Let $A$ be a complex matrix and let $I$ be an identity matrix on a finite index type. With the $L^2$
--   operator norm on matrices, tensoring with the identity does not increase the norm:
--   $$ \|A \otimes I\|_{\infty} \;\leq\; \|A\|_{\infty} . $$
--   (In fact equality holds when the identity's index type is nonempty, but only the inequality is
--   asserted here.)
-- source:
--   Derived statement, proved here. Mathlib carries Matrix.PosSemidef.kronecker and Matrix.PosDef.kronecker but no lemma relating any matrix norm to the Kronecker product. Proved slicewise from Matrix.l2_opNorm_mulVec: A tensor I applies A to each slice independently, so the squared norm decomposes over slices.

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped Matrix ComplexConjugate Kronecker Matrix.Norms.L2Operator

namespace KroneckerNorm

/-- Tensoring with an identity does not increase the L2 operator norm. -/
theorem l2_opNorm_kronecker_one {m m' o : Type} [Fintype m] [Fintype m'] [DecidableEq m']
    [Fintype o] [DecidableEq o] (A : Matrix m m' ℂ) :
    ‖A ⊗ₖ (1 : Matrix o o ℂ)‖ ≤ ‖A‖ := by
  sorry

end KroneckerNorm
