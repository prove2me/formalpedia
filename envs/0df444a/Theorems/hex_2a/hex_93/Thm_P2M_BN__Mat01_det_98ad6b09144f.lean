-- Prove2me | Theorems.hex_2a.hex_93.Thm_P2M_BN__Mat01_det_98ad6b09144f
-- name    : P2M_BN__Mat01_det_98ad6b09144f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:11.623922+00:00
-- url     : https://prove2.me/theorems/2a93f5fb-fb1e-5229-aa61-f8131a395ebd
-- title:
--   P2 M BN  Mat01 det 98ad6b09144f: P2 M BN  Mat01 det 98ad6b09144f
-- statement:
--   The P2 M BN  Mat01 det 98ad6b09144f construction uses the P2 M BN  Mat01 det 98ad6b09144f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L207-L219
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L207-L219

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

theorem P2M_BN__Mat01_det_98ad6b09144f (γ : ℝ) (_hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc).det =
      D2 t q * (γ + a0 t q) / γ := by sorry

alias «BN».«𝒦Mat01_det» := P2M_BN__Mat01_det_98ad6b09144f
