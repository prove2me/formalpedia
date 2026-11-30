-- Prove2me | Theorems.hex_14.hex_31.Thm_Auto_lintegral_enorm_psiPer_eq
-- name    : Auto.lintegral_enorm_psiPer_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:41:46.198139+00:00
-- url     : https://prove2.me/theorems/1431d87f-e160-51a0-a613-ba61c160caf6
-- title:
--   Auto: lintegral enorm psi Per eq
-- statement:
--   **Lemma 4.1, second half**: the `L¹` mass of the periodizing function does not depend
--   on the scale.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1012-L1038
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1012-L1038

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

theorem Auto.lintegral_enorm_psiPer_eq (s : ℕ) :
    ∫⁻ y, ‖psiPer s y‖ₑ = ∫⁻ y, ‖psiPer 0 y‖ₑ := by sorry
