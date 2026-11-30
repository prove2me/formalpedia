-- Prove2me | Theorems.hex_10.hex_0e.Thm_BN_truncSq_eq_sq
-- name    : BN.truncSq_eq_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:02.28839+00:00
-- url     : https://prove2.me/theorems/100e42e0-b822-5ada-baa5-5d767a307377
-- title:
--   BN: trunc Sq eq sq
-- statement:
--   The BN construction uses the trunc Sq eq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L40-L41
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L40-L41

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

theorem BN.truncSq_eq_sq {ti x : ℝ} (h : ti ≤ x) : truncSq ti x = (x - ti) ^ 2 := by sorry
