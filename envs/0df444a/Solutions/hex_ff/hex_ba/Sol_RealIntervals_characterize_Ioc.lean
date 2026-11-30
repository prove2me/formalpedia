-- Prove2me | solution 1 for RealIntervals.characterize_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:36:54.796352+00:00
-- url     : https://prove2.me/submissions/831f7747-37f8-4ec3-9b70-b2f584d0bf6b

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_77.hex_d8.Thm_RealIntervals_connected_bdd_subset_contains_Ioo
import Theorems.hex_00.hex_6e.Thm_RealIntervals_excluded_infX_lt_x
import Theorems.hex_91.hex_3a.Thm_RealIntervals_Ioc_Ioo_with_endpoint

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X) {infX supX : ℝ}
    (inf_lt_sup : infX < supX)
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    (infX_X : infX ∉ X) (supX_X : supX ∈ X)
    : X = Ioc infX supX := by
  apply Subset.antisymm
  . intro x xX
    exact ⟨excluded_infX_lt_x xX h_infX infX_X,
           h_supX.1 xX⟩
  . rw [Ioc_Ioo_with_endpoint inf_lt_sup, union_subset_iff]
    exact ⟨connected_bdd_subset_contains_Ioo conn h_infX h_supX,
           singleton_subset_iff.mpr supX_X⟩
end RealIntervals
