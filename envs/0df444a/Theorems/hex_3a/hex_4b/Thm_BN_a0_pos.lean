-- Prove2me | Theorems.hex_3a.hex_4b.Thm_BN_a0_pos
-- name    : BN.a0_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:18:44.982223+00:00
-- url     : https://prove2.me/theorems/3a4b44a2-4f7f-55e4-9592-e1eb3592a140
-- title:
--   BN: a0 pos
-- statement:
--   `a₀ = 1 + ∑ qᵢ` is positive when each `qᵢ` is.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L26-L29
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L26-L29

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.a0_pos (hq : ∀ i, 0 < q i) : 0 < a0 t q := by sorry
