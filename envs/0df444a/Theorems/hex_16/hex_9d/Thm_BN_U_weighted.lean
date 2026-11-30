-- Prove2me | Theorems.hex_16.hex_9d.Thm_BN_U_weighted
-- name    : BN.U_weighted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:27:52.08132+00:00
-- url     : https://prove2.me/theorems/169d6acd-d939-5c81-890c-a05e468231ba
-- title:
--   BN: U weighted
-- statement:
--   The BN construction uses the U weighted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L390-L396
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L390-L396

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.U_weighted (γ x : ℝ) (hγ : 0 < γ) :
    a0 t q * U t q γ x 1 + Real.sqrt 2 * m t q 1 * U t q γ x 0 =
      Real.sqrt 2 * P t q x := by sorry
