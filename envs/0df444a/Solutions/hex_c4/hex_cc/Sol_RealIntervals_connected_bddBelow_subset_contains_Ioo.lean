-- Prove2me | solution 1 for RealIntervals.connected_bddBelow_subset_contains_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:34:01.000748+00:00
-- url     : https://prove2.me/submissions/d0439a5d-1baf-450d-bbd8-c7d4ddefa294

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_4a.hex_e0.Thm_RealIntervals_ordconn_of_connected

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} {infX : ℝ} {x : ℝ}
    (conn : IsConnected X) (h_infX : IsGLB X infX) (xX : x ∈ X)
    : Ioo infX x ⊆ X := by
  intro y ⟨infX_lt_y, y_lt_x⟩
  by_cases h: ∃ z ∈ X, z ≤ y
  . rcases h with ⟨z, zX, z_le_y⟩
    have : Icc z x ⊆ X := ordconn_of_connected conn z zX x xX
    exact this ⟨z_le_y, LT.lt.le y_lt_x⟩
  . push Not at h
    have : y ∈ lowerBounds X := fun z ↦ fun zX ↦ LT.lt.le (h z zX)
    have : y ≤ infX := h_infX.2 this
    linarith
end RealIntervals
