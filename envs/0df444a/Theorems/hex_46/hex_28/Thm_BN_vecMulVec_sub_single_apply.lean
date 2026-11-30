-- Prove2me | Theorems.hex_46.hex_28.Thm_BN_vecMulVec_sub_single_apply
-- name    : BN.vecMulVec_sub_single_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:37:49.612813+00:00
-- url     : https://prove2.me/theorems/46285fdd-989b-5eed-ad29-eb10c9306e34
-- title:
--   BN: vec Mul Vec sub single apply
-- statement:
--   Entries of the rank-one Laplacian `vecMulVec (e i - e j) (e i - e j)`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L110-L119
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L110-L119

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

theorem BN.vecMulVec_sub_single_apply [DecidableEq n] {i j : n} (hij : i ≠ j)
    (a b : n) :
    vecMulVec (e i - e j) (e i - e j) a b =
      if a = i ∧ b = i then 1
      else if a = j ∧ b = j then 1
      else if a = i ∧ b = j then -1
      else if a = j ∧ b = i then -1
      else 0 := by sorry
