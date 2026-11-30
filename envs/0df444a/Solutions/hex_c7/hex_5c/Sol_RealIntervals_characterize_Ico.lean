-- Prove2me | solution 1 for RealIntervals.characterize_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:36:57.713185+00:00
-- url     : https://prove2.me/submissions/da190c63-4bdb-4564-b4a6-59c4f1ce6d42

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_77.hex_d8.Thm_RealIntervals_connected_bdd_subset_contains_Ioo
import Theorems.hex_9d.hex_3f.Thm_RealIntervals_x_lt_excluded_supX
import Theorems.hex_32.hex_34.Thm_RealIntervals_Ico_Ioo_with_endpoint

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X) {infX supX : ℝ}
    (inf_lt_sup : infX < supX)
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    (infX_X : infX ∈ X) (supX_X : supX ∉ X)
    : X = Ico infX supX := by
  apply Subset.antisymm
  . intro x xX
    exact ⟨h_infX.1 xX,
           x_lt_excluded_supX xX h_supX supX_X⟩
  . rw [Ico_Ioo_with_endpoint inf_lt_sup, union_subset_iff]
    exact ⟨connected_bdd_subset_contains_Ioo conn h_infX h_supX,
           singleton_subset_iff.mpr infX_X⟩
end RealIntervals
