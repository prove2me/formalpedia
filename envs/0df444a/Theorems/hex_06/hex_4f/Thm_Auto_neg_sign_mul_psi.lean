-- Prove2me | Theorems.hex_06.hex_4f.Thm_Auto_neg_sign_mul_psi
-- name    : Auto.neg_sign_mul_psi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:55:13.306122+00:00
-- url     : https://prove2.me/theorems/064ff4a8-8442-5c4e-874e-d5c4bbf500da
-- title:
--   Auto: neg sign mul psi
-- statement:
--   The sign weight collapses against the one-sided bump.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1135-L1157
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1135-L1157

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
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]

theorem Auto.neg_sign_mul_psi {s : ℕ} (i j : ℤ) :
    -((((i - j).sign : ℝ)) : ℂ) * ((psi (((2:ℝ)⁻¹) ^ s * ((j : ℝ) - (i : ℝ))) : ℝ) : ℂ)
      = ((psi (((2:ℝ)⁻¹) ^ s * ((j : ℝ) - (i : ℝ))) : ℝ) : ℂ) := by sorry
