-- Prove2me | Theorems.hex_06.hex_8c.Thm_P2M_BN___add_a0_ne_zero_0566909c5143
-- name    : P2M_BN___add_a0_ne_zero_0566909c5143
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:24:50.839583+00:00
-- url     : https://prove2.me/theorems/068cc4a1-60b1-5570-b623-887a06826e71
-- title:
--   P2 M BN   add a0 ne zero 0566909c5143: P2 M BN   add a0 ne zero 0566909c5143
-- statement:
--   The P2 M BN   add a0 ne zero 0566909c5143 construction uses the P2 M BN   add a0 ne zero 0566909c5143 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L34-L35
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L34-L35

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___add_a0_ne_zero_0566909c5143 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) : γ + a0 t q ≠ 0 := by sorry

alias «BN».«γ_add_a0_ne_zero» := P2M_BN___add_a0_ne_zero_0566909c5143
