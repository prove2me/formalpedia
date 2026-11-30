-- Prove2me | Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
-- name    : BN.posPart_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:22.232045+00:00
-- url     : https://prove2.me/theorems/416db45e-d166-5def-8ec3-b3f2629e8957
-- title:
--   BN: pos Part apply
-- statement:
--   The BN construction uses the pos Part apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L85-L87
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L85-L87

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

theorem BN.posPart_apply (X : Matrix m n ℝ) (i : m) (j : n) :
    posPart X i j = max (X i j) 0 := by sorry

attribute [defeq] BN.posPart_apply
