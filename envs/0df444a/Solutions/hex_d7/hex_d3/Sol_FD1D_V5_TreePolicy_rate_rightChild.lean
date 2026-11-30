-- Prove2me | solution 1 for FD1D.V5.TreePolicy.rate_rightChild
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:37:56.643141+00:00
-- url     : https://prove2.me/submissions/a197f8af-8a23-4272-b652-ec6bdc552684

import Definitions.hex_a0.hex_65.Def_FD1D_V5_LocalBellman
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Theorems.hex_94.hex_10.Thm_FD1D_V5_TreePolicy_rate_root
import Theorems.hex_02.hex_30.Thm_FD1D_V5_TreePolicy_rate_leftChild
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.weightedLevel_zero


attribute [local simp] FD1D.V5.TreePolicy.rate_root
attribute [local simp] FD1D.V5.TreePolicy.rate_leftChild

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreePolicy
noncomputable section
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreePolicy
theorem _root_.solution (I : AggregatedInventory L m) (a : ℝ)
    (d : ℕ) (v : DyadicNode d) :
    rate I a (d + 1) (rightChild v) =
      rateRight a (intervalMass d v) (rate I a d v)
        (I.count (d + 1) (leftChild v))
        (I.count (d + 1) (rightChild v)) := by
  simp [rate, childRate, rightChild, intervalMass,
    show (1 : Fin 2) ≠ 0 by decide]
end FD1D.V5.TreePolicy
