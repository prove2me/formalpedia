-- Prove2me | Theorems.hex_21.hex_ce.Thm_P2M_BN___00_6cb26900b0d2
-- name    : P2M_BN___00_6cb26900b0d2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:40.902454+00:00
-- url     : https://prove2.me/theorems/21cee077-425e-4029-94cc-bda5e222988e
-- title:
--   P2 M BN   00 6cb26900b0d2: P2 M BN   00 6cb26900b0d2
-- statement:
--   The P2 M BN   00 6cb26900b0d2 construction uses the P2 M BN   00 6cb26900b0d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L116-L118
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L116-L118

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

theorem P2M_BN___00_6cb26900b0d2 : 𝒜 t q 0 0 = a0 t q := by sorry

alias «BN».«𝒜_00» := P2M_BN___00_6cb26900b0d2
