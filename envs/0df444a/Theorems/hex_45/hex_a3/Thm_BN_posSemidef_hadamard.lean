-- Prove2me | Theorems.hex_45.hex_a3.Thm_BN_posSemidef_hadamard
-- name    : BN.posSemidef_hadamard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:27:55.163424+00:00
-- url     : https://prove2.me/theorems/45a3da73-80b5-52a6-b908-fd0d45ca09b9
-- title:
--   BN: pos Semidef hadamard
-- statement:
--   **Schur product theorem** (real PSD version): the Hadamard product of
--   positive semidefinite matrices is positive semidefinite.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L212-L218
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L212-L218

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem BN.posSemidef_hadamard [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (X ⊙ Y).PosSemidef := by sorry
