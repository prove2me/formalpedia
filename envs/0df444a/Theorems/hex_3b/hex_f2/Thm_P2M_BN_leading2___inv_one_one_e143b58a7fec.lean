-- Prove2me | Theorems.hex_3b.hex_f2.Thm_P2M_BN_leading2___inv_one_one_e143b58a7fec
-- name    : P2M_BN_leading2___inv_one_one_e143b58a7fec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:21:16.625501+00:00
-- url     : https://prove2.me/theorems/3bf2f840-2d05-5c9f-ac6c-adc5f854ce11
-- title:
--   P2 M BN leading2   inv one one e143b58a7fec: P2 M BN leading2   inv one one e143b58a7fec
-- statement:
--   The P2 M BN leading2   inv one one e143b58a7fec construction uses the P2 M BN leading2   inv one one e143b58a7fec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L93-L99
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L93-L99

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

theorem P2M_BN_leading2___inv_one_one_e143b58a7fec (hq : ∀ i, 0 < q i) :
    ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 1 = a0 t q / D2 t q := by sorry

alias «BN».«leading2_𝒜_inv_one_one» := P2M_BN_leading2___inv_one_one_e143b58a7fec
