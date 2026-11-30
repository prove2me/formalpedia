-- Prove2me | Theorems.hex_2c.hex_4a.Thm_BN_m_zero
-- name    : BN.m_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:09:46.484647+00:00
-- url     : https://prove2.me/theorems/2c4a7646-bdff-562b-9075-f7571d9bab14
-- title:
--   BN: m zero
-- statement:
--   The BN construction uses the m zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L88-L89
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L88-L89

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.m_zero : m t q 0 = ∑ i, q i := by sorry
