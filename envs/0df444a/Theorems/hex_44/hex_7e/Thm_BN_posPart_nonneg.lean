-- Prove2me | Theorems.hex_44.hex_7e.Thm_BN_posPart_nonneg
-- name    : BN.posPart_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:08.307263+00:00
-- url     : https://prove2.me/theorems/447eb5f9-d3f0-4aec-893b-69161b4fff2d
-- title:
--   BN: pos Part nonneg
-- statement:
--   The BN construction uses the pos Part nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L89-L91
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Inner.lean#L89-L91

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

theorem BN.posPart_nonneg (X : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ posPart X i j := by sorry
