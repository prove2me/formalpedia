-- Prove2me | Theorems.hex_10.hex_30.Thm_Auto_sub_capSector_subset_Eband
-- name    : Auto.sub_capSector_subset_Eband
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:25.033413+00:00
-- url     : https://prove2.me/theorems/10302ac8-3002-54dc-9e87-48f9f566984f
-- title:
--   Auto: sub cap Sector subset Eband
-- statement:
--   **(3.8) rescaled**: a difference set at dyadic scale `s` lies in the band `E_s`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L347-L375
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L347-L375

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

theorem Auto.sub_capSector_subset_Eband {w D d : ℝ} (hw : 0 < w) (hd : 11 * w ≤ d)
    {s : ℕ} (hlo : 2 ^ s * D / 2 ≤ d) (hhi : d ≤ 2 * (2 ^ s * D)) {t t' : ℝ}
    (hdd : |t - t'| = d) :
    capSector w (capInterval w t) - capSector w (capInterval w t') ⊆ Eband D s := by sorry
