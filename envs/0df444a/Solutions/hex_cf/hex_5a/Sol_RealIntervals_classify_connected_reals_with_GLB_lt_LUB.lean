-- Prove2me | solution 1 for RealIntervals.classify_connected_reals_with_GLB_lt_LUB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:38:23.108807+00:00
-- url     : https://prove2.me/submissions/fe579dac-2943-45c4-aac7-aaaf0f10d967

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_2b.hex_98.Thm_RealIntervals_characterize_Ioo
import Theorems.hex_ff.hex_ba.Thm_RealIntervals_characterize_Ioc
import Theorems.hex_c7.hex_5c.Thm_RealIntervals_characterize_Ico
import Theorems.hex_82.hex_b0.Thm_RealIntervals_characterize_Icc

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution
  {X : Set ℝ} (conn : IsConnected X) {infX supX : ℝ}
  (h_infX : IsGLB X infX) (h_supX : IsLUB X supX) (lt : infX < supX)
  : isBoundedInterval X := by
  by_cases infX_X : infX ∈ X
  . by_cases supX_X : supX ∈ X
    . use ⟨infX, supX, lt, IccKind⟩
      exact characterize_Icc conn h_infX h_supX infX_X supX_X
    . use ⟨infX, supX, lt, IcoKind⟩
      exact characterize_Ico conn lt h_infX h_supX infX_X supX_X
  . by_cases supX_X : supX ∈ X
    . use ⟨infX, supX, lt, IocKind⟩
      exact characterize_Ioc conn lt h_infX h_supX infX_X supX_X
    . use ⟨infX, supX, lt, IooKind⟩
      exact characterize_Ioo conn h_infX h_supX infX_X supX_X
end RealIntervals
