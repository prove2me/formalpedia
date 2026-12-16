-- Prove2me | Theorems.hex_03.hex_f7.Thm_Sublemma_MO_mo_346962
-- name    : Sublemma.MO.mo_346962
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:18.686221+00:00
-- url     : https://prove2.me/theorems/03f720f4-7c17-5a1f-81fe-8fd0bcd21d6a
-- title:
--   A quarter-turn cannot be similar to a real symmetric matrix
-- statement:
--   Prove that the real matrix $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ cannot be conjugated by an invertible real matrix to a symmetric matrix.
-- source:
--   https://mathoverflow.net/questions/346962

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_28.hex_2c.Def_Sublemma_Defs_mo_346962

set_option autoImplicit false

open Sublemma.Defs.mo_346962
open Problem

namespace Sublemma.MO
theorem mo_346962 : ∀ P Q S : Matrix (Fin 2) (Fin 2) ℝ,
    P * Q = 1 → Q * P = 1 → S.transpose = S → S = Q * T * P → False := by sorry
end Sublemma.MO
