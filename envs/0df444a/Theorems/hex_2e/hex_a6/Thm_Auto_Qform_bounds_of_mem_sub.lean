-- Prove2me | Theorems.hex_2e.hex_a6.Thm_Auto_Qform_bounds_of_mem_sub
-- name    : Auto.Qform_bounds_of_mem_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:27:57.402595+00:00
-- url     : https://prove2.me/theorems/2ea6effc-fd7d-59f0-9bd1-97015e038491
-- title:
--   Auto: Qform bounds of mem sub
-- statement:
--   **(3.8)**: between two caps with centres `d ≥ 11 w` apart, `-Q` is comparable to
--   `d²`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L295-L303
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L295-L303

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped Pointwise

theorem Auto.Qform_bounds_of_mem_sub {w d : ℝ} (hw : 0 < w) (hd : 11 * w ≤ d) {I J : Set ℝ}
    (hIJ : ∀ s ∈ I, ∀ t ∈ J, d - w ≤ |s - t| ∧ |s - t| ≤ d + w) :
    ∀ ξ ∈ capSector w I - capSector w J,
      (1 / 2) * d ^ 2 ≤ -Qform ξ ∧ -Qform ξ ≤ 5 * d ^ 2 := by sorry
