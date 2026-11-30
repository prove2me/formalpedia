-- Prove2me | Theorems.hex_44.hex_61.Thm_P2M_BN_inv__Mat_zero_zero_4852a7e1546a
-- name    : P2M_BN_inv__Mat_zero_zero_4852a7e1546a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:11:27.465234+00:00
-- url     : https://prove2.me/theorems/44619231-6dff-44c5-a377-f0bcebb8b3ff
-- title:
--   P2 M BN inv  Mat zero zero 4852a7e1546a: P2 M BN inv  Mat zero zero 4852a7e1546a
-- statement:
--   The P2 M BN inv  Mat zero zero 4852a7e1546a construction uses the P2 M BN inv  Mat zero zero 4852a7e1546a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L251-L256
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L251-L256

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

theorem P2M_BN_inv__Mat_zero_zero_4852a7e1546a (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    1 / 𝒦Mat t q γ 0 0 = γ / (a0 t q * (γ + a0 t q)) := by sorry

alias «BN».«inv_𝒦Mat_zero_zero» := P2M_BN_inv__Mat_zero_zero_4852a7e1546a
