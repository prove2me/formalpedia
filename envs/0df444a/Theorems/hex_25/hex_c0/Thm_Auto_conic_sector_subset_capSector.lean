-- Prove2me | Theorems.hex_25.hex_c0.Thm_Auto_conic_sector_subset_capSector
-- name    : Auto.conic_sector_subset_capSector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:03:09.129664+00:00
-- url     : https://prove2.me/theorems/25c0abc2-67fb-47bc-8adb-6a093089fc50
-- title:
--   Auto: conic sector subset cap Sector
-- statement:
--   The sectors in `Defs.lean` are contained in the equal-width caps of the cone proof.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L390-L406
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L390-L406

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
open FourierTransform SchwartzMap LineDeriv

theorem Auto.conic_sector_subset_capSector {N : ℕ} (j : Fin N) :
    Superorthogonal.CDW.conic_sector j ⊆
      capSector (1 / (N : ℝ))
        (capInterval (1 / (N : ℝ)) (((j : ℝ) + 1 / 2) * (1 / (N : ℝ)))) := by sorry
