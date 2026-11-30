-- Prove2me | Theorems.hex_07.hex_88.Thm_BN_D2_pos
-- name    : BN.D2_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:34.059166+00:00
-- url     : https://prove2.me/theorems/078836ed-ea02-52c4-8088-ac42f0ed9f78
-- title:
--   BN: D2 pos
-- statement:
--   The BN construction uses the D2 pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L176-L178
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L176-L178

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

theorem BN.D2_pos (hq : ∀ i, 0 < q i) : 0 < D2 t q := by sorry
