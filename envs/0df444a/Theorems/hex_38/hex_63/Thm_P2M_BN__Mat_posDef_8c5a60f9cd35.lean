-- Prove2me | Theorems.hex_38.hex_63.Thm_P2M_BN__Mat_posDef_8c5a60f9cd35
-- name    : P2M_BN__Mat_posDef_8c5a60f9cd35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:55.001602+00:00
-- url     : https://prove2.me/theorems/386393bb-b5a9-523e-923a-b7b2c3892a14
-- title:
--   P2 M BN  Mat pos Def 8c5a60f9cd35: P2 M BN  Mat pos Def 8c5a60f9cd35
-- statement:
--   The P2 M BN  Mat pos Def 8c5a60f9cd35 construction uses the P2 M BN  Mat pos Def 8c5a60f9cd35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L202-L206
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L202-L206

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

theorem P2M_BN__Mat_posDef_8c5a60f9cd35 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    (𝒦Mat t q γ).PosDef := by sorry

alias «BN».«𝒦Mat_posDef» := P2M_BN__Mat_posDef_8c5a60f9cd35
