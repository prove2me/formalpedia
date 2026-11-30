-- Prove2me | Theorems.hex_0a.hex_38.Thm_Auto_Kker_eq_finsum
-- name    : Auto.Kker_eq_finsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:50:09.859568+00:00
-- url     : https://prove2.me/theorems/0a38a973-06e7-5fb4-84c6-f138dd24a2f0
-- title:
--   Auto: Kker eq finsum
-- statement:
--   The kernel as a finite sum over the contributing frequencies.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1077-L1082
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1077-L1082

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

theorem Auto.Kker_eq_finsum (s : ℕ) (θ : ℝ) :
    Kker s θ = ∑ n ∈ Finset.Icc (⌊(2:ℝ) ^ s / 2⌋) (⌈(2:ℝ) ^ s * 2⌉),
      (psi (((2:ℝ)⁻¹) ^ s * n) : ℂ) * eZ n θ := by sorry
