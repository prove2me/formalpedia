-- Prove2me | Theorems.hex_44.hex_28.Thm_Sublemma_MO_mo_278981
-- name    : Sublemma.MO.mo_278981
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:03.555389+00:00
-- url     : https://prove2.me/theorems/4428ff72-1acf-59d3-ae7e-235b9cf8b810
-- title:
--   The determinant of the real form of a Hermitian matrix is the square of its determinant
-- statement:
--   # The determinant of the real form of a Hermitian matrix is the square of its determinant
--
--   Source: https://mathoverflow.net/questions/278981
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   The question looks for linear spaces of real matrices on which the determinant is a perfect power
--   of another polynomial. One of its examples: embed the `m × m` complex Hermitian matrices into the
--   real `2m × 2m` matrices by replacing `i` with the matrix `[[0, -1], [1, 0]]`, i.e. a complex entry
--   `a + b i` becomes the `2 × 2` block `[[a, -b], [b, a]]`; then "it is easily checked" that the
--   real determinant equals the square of the Hermitian determinant.
--
--   What is formalized: for every `m` and every Hermitian `H : Matrix (Fin m) (Fin m) ℂ`, the
--   determinant `det H` is real and the real `2m × 2m` matrix `Hreal H` (rows and columns indexed by
--   `Fin m × Fin 2`, the entry in row `(j, a)` and column `(k, b)` being entry `(a, b)` of the block
--   `[[Re H j k, -Im H j k], [Im H j k, Re H j k]]`) has determinant `(det H).re ^ 2`.
--   What is NOT formalized: the other examples of the question (Pfaffian, the quaternionic and
--   octonionic cases) and the actual question of which spaces of matrices have this property.
-- source:
--   https://mathoverflow.net/questions/278981

import Mathlib
import Definitions.hex_6a.hex_b9.Def_Sublemma_Rem_mo_278981

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_278981 : ∀ (m : ℕ) (H : Matrix (Fin m) (Fin m) ℂ), H.IsHermitian →
    H.det.im = 0 ∧ (Hreal H).det = (H.det.re) ^ 2 := by sorry
end Sublemma.MO
