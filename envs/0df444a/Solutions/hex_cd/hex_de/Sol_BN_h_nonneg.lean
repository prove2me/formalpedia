-- Prove2me | solution 1 for BN.h_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:29:37.139515+00:00
-- url     : https://prove2.me/submissions/c50f2d79-ef6c-4628-af3c-6e40d3823d41

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Theorems.hex_bb.hex_ea.Thm_BN_truncSq_nonneg

set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) (x : ℝ) : 0 ≤ h t q x :=
  sum_nonneg fun i _ ↦ mul_nonneg (hq i).le (truncSq_nonneg (t i) x)
end BN
