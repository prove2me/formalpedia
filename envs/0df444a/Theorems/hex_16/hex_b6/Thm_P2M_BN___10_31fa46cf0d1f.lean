-- Prove2me | Theorems.hex_16.hex_b6.Thm_P2M_BN___10_31fa46cf0d1f
-- name    : P2M_BN___10_31fa46cf0d1f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:38.861043+00:00
-- url     : https://prove2.me/theorems/16b638a1-cffc-5ac6-98c3-977b83456557
-- title:
--   P2 M BN   10 31fa46cf0d1f: P2 M BN   10 31fa46cf0d1f
-- statement:
--   The P2 M BN   10 31fa46cf0d1f construction uses the P2 M BN   10 31fa46cf0d1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L147-L155
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L147-L155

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

theorem P2M_BN___10_31fa46cf0d1f : 𝒜 t q 1 0 = -Real.sqrt 2 * m t q 1 := by sorry

alias «BN».«𝒜_10» := P2M_BN___10_31fa46cf0d1f
