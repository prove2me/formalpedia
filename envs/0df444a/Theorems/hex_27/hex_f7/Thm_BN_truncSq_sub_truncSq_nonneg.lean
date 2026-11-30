-- Prove2me | Theorems.hex_27.hex_f7.Thm_BN_truncSq_sub_truncSq_nonneg
-- name    : BN.truncSq_sub_truncSq_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:20.026914+00:00
-- url     : https://prove2.me/theorems/27f78241-0cac-5add-9af8-ec6294c43457
-- title:
--   BN: trunc Sq sub trunc Sq nonneg
-- statement:
--   For `x ≥ 0` and `0 < tᵢ ≤ tⱼ`, the truncated squares are antitone in the
--   threshold.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L158-L171
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L158-L171

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)

theorem BN.truncSq_sub_truncSq_nonneg {ti tj x : ℝ} (_hx : 0 ≤ x) (_hti : 0 < ti)
    (htij : ti ≤ tj) : 0 ≤ truncSq ti x - truncSq tj x := by sorry
