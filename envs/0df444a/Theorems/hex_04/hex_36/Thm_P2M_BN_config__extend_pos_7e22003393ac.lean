-- Prove2me | Theorems.hex_04.hex_36.Thm_P2M_BN_config__extend_pos_7e22003393ac
-- name    : P2M_BN_config__extend_pos_7e22003393ac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:48:54.078168+00:00
-- url     : https://prove2.me/theorems/043684b0-0bf1-5e30-ad5a-1dd3e36a7849
-- title:
--   P2 M BN config  extend pos 7e22003393ac: P2 M BN config  extend pos 7e22003393ac
-- statement:
--   The enlarged configuration has `γ > 0` (needs at least one `z`-index).
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L241-L250
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L241-L250

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem P2M_BN_config__extend_pos_7e22003393ac [NeZero k] (s t : Fin k → ℝ) {ρ : Fin p → ℝ}
    (hρ : ∀ j, 0 < ρ j) (x : Fin p → ℝ) (hs : ∀ i, 0 < s i) {ε : ℝ}
    (hε : 0 < ε) {xstar : ℝ} (hxstar : ∀ i, t i < xstar) :
    0 < configγ s t (configExtendρ ρ ε) (configExtendx x xstar) := by sorry

alias «BN».«configγ_extend_pos» := P2M_BN_config__extend_pos_7e22003393ac
