-- Prove2me | Theorems.hex_46.hex_52.Thm_Auto_det3_cycle
-- name    : Auto.det3_cycle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:18:47.950541+00:00
-- url     : https://prove2.me/theorems/465200c9-7e23-5b83-af69-7d8ea141ce26
-- title:
--   Auto: det3 cycle
-- statement:
--   The determinant is invariant under cyclic permutations.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L62-L64
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L62-L64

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

theorem Auto.det3_cycle (u v w : EuclideanSpace ℝ (Fin 3)) : det3 w u v = det3 u v w := by sorry
