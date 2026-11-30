-- Prove2me | Theorems.hex_39.hex_9f.Thm_BN_dotProduct_mulVec_fin3
-- name    : BN.dotProduct_mulVec_fin3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:20:07.262141+00:00
-- url     : https://prove2.me/theorems/399f8870-cf37-5a21-b8c3-7884f157d564
-- title:
--   BN: dot Product mul Vec fin3
-- statement:
--   The BN construction uses the dot Product mul Vec fin3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L34-L39
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L34-L39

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

theorem BN.dotProduct_mulVec_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) (z w : Fin 3 → ℝ) :
    z ⬝ᵥ M *ᵥ w =
      z 0 * (M 0 0 * w 0 + M 0 1 * w 1 + M 0 2 * w 2) +
      z 1 * (M 1 0 * w 0 + M 1 1 * w 1 + M 1 2 * w 2) +
      z 2 * (M 2 0 * w 0 + M 2 1 * w 1 + M 2 2 * w 2) := by sorry
