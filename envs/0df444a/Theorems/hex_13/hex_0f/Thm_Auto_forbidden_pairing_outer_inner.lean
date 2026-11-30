-- Prove2me | Theorems.hex_13.hex_0f.Thm_Auto_forbidden_pairing_outer_inner
-- name    : Auto.forbidden_pairing_outer_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:33.871012+00:00
-- url     : https://prove2.me/theorems/130fdaff-7954-54e2-8861-2765ee4c7b33
-- title:
--   Auto: forbidden pairing outer inner
-- statement:
--   **Second forbidden pairing**: `ξ₁ + ξ₄ = ξ₂ + ξ₃` is impossible.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L140-L147
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L140-L147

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

theorem Auto.forbidden_pairing_outer_inner {ξ₁ ξ₂ ξ₃ ξ₄ : EuclideanSpace ℝ (Fin 3)}
    (h₁ : 0 < det3 ξ₁ ξ₂ ξ₃) (h₄ : 0 < det3 ξ₂ ξ₃ ξ₄) :
    ξ₁ + ξ₄ ≠ ξ₂ + ξ₃ := by sorry
