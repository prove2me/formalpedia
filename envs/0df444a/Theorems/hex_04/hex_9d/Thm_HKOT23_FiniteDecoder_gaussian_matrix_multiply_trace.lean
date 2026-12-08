-- Prove2me | Theorems.hex_04.hex_9d.Thm_HKOT23_FiniteDecoder_gaussian_matrix_multiply_trace
-- name    : HKOT23.FiniteDecoder.gaussian_matrix_multiply_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:20:28.369859+00:00
-- url     : https://prove2.me/theorems/049dbab0-e2f6-5518-a8d4-b447e22a58ae
-- title:
--   Safe arithmetic trace for Gaussian integer matrix multiplication
-- statement:
--   Under explicit signed-word bounds, there is a uniform arithmetic trace computing all real and imaginary entries of the product of two Gaussian integer matrices while preserving their input registers. A d by d product uses 9d cubed instructions. This is the matrix product primitive for rational basis reconstruction and exact power iteration.
-- source:
--   Implementation auxiliary for finite tomography in Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open Section5Verified.HermiteArithmetic

theorem HKOT23.FiniteDecoder.gaussian_matrix_multiply_trace {d : ℕ} (aRe aIm bRe bIm : Fin d → Fin d → ℕ)
    (r zero M N w : ℕ) (hz : zero < r)
    (hprior : ∀ i j, aRe i j < r ∧ aIm i j < r ∧ bRe i j < r ∧ bIm i j < r)
    (hfit : (2*d)*(M*N) < 2^w) :
    ∃ (code : List Instruction) (outRe outIm : Fin d → Fin d → ℕ),
      code.length = 9*d^3 ∧
        ∀ u : ℕ → ℤ, u zero = 0 →
          (∀ i j, (u (aRe i j)).natAbs ≤ M ∧ (u (aIm i j)).natAbs ≤ M ∧
            (u (bRe i j)).natAbs ≤ N ∧ (u (bIm i j)).natAbs ≤ N) →
          let A : Section5IntegerMatrix d := ⟨fun i j => u (aRe i j),fun i j => u (aIm i j)⟩
          let B : Section5IntegerMatrix d := ⟨fun i j => u (bRe i j),fun i j => u (bIm i j)⟩
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∀ i j, outRe i j < r+code.length ∧ outIm i j < r+code.length ∧
            run u code (outRe i j) = (A.mul B).re i j ∧
            run u code (outIm i j) = (A.mul B).im i j := by sorry
