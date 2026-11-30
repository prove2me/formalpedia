-- Prove2me | Theorems.hex_46.hex_68.Thm_BN_Vvec_one
-- name    : BN.Vvec_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:55:28.631424+00:00
-- url     : https://prove2.me/theorems/4668e8b3-3b47-4a9d-af04-1989dddf3ba1
-- title:
--   BN: Vvec one
-- statement:
--   The BN construction uses the Vvec one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L174-L175
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L174-L175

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

theorem BN.Vvec_one : Vvec t q 1 = -Real.sqrt 2 * m t q 1 := by sorry
