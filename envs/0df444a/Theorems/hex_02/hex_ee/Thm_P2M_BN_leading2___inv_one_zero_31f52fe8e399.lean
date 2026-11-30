-- Prove2me | Theorems.hex_02.hex_ee.Thm_P2M_BN_leading2___inv_one_zero_31f52fe8e399
-- name    : P2M_BN_leading2___inv_one_zero_31f52fe8e399
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:08.512504+00:00
-- url     : https://prove2.me/theorems/02eeca76-4f1d-5fd1-8e59-591e268838f8
-- title:
--   P2 M BN leading2   inv one zero 31f52fe8e399: P2 M BN leading2   inv one zero 31f52fe8e399
-- statement:
--   The P2 M BN leading2   inv one zero 31f52fe8e399 construction uses the P2 M BN leading2   inv one zero 31f52fe8e399 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L101-L108
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L101-L108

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

theorem P2M_BN_leading2___inv_one_zero_31f52fe8e399 (hq : ∀ i, 0 < q i) :
    ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 =
      Real.sqrt 2 * m t q 1 / D2 t q := by sorry

alias «BN».«leading2_𝒜_inv_one_zero» := P2M_BN_leading2___inv_one_zero_31f52fe8e399
