-- Prove2me | Theorems.hex_00.hex_1e.Thm_Auto_fourierInv_dilate
-- name    : Auto.fourierInv_dilate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:41:37.078943+00:00
-- url     : https://prove2.me/theorems/001eefb0-2658-5c7a-aea3-b3c8f8be6702
-- title:
--   Auto: fourier Inv dilate
-- statement:
--   **Fourier dilation.** The pinned Mathlib has no dilation lemma for the Fourier
--   transform, so this is derived from the defining integral by the substitution `v = a u`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L977-L994
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L977-L994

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
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff

theorem Auto.fourierInv_dilate (Φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕⁻ (fun x ↦ Φ (a⁻¹ * x)) w = a • 𝓕⁻ Φ (a * w) := by sorry
