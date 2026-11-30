-- Prove2me | solution 1 for BN.posSemidef_vecMulVec_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:41:25.60613+00:00
-- url     : https://prove2.me/submissions/bcd87f3a-b94e-4cd4-991b-15200cb8c1a7

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]
namespace BN
theorem _root_.solution (p : n → ℝ) : (vecMulVec p p).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (by
    rw [isHermitian_iff_isSymm]
    exact transpose_vecMulVec p p) fun x ↦ by
    have : x ⬝ᵥ (vecMulVec p p *ᵥ x) = (p ⬝ᵥ x) ^ 2 := by
      simp [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_comm, sq]
    simpa [this] using sq_nonneg (p ⬝ᵥ x)
end BN
