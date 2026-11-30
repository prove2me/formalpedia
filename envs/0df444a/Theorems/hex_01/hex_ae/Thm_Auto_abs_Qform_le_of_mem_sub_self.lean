-- Prove2me | Theorems.hex_01.hex_ae.Thm_Auto_abs_Qform_le_of_mem_sub_self
-- name    : Auto.abs_Qform_le_of_mem_sub_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:26:25.25113+00:00
-- url     : https://prove2.me/theorems/01aeabd0-6300-58d8-a505-becc594f1904
-- title:
--   Auto: abs Qform le of mem sub self
-- statement:
--   **(3.7)**: within one cap, `|Q| ≤ 6 w²` on the difference set.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L269-L275
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L269-L275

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

theorem Auto.abs_Qform_le_of_mem_sub_self {w : ℝ} (hw : 0 < w) {I : Set ℝ}
    (hI : ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ w) :
    ∀ ξ ∈ capSector w I - capSector w I, |Qform ξ| ≤ 6 * w ^ 2 := by sorry
