-- Prove2me | Theorems.hex_35.hex_94.Thm_Auto_sq_integral_weighted_le
-- name    : Auto.sq_integral_weighted_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:30:13.987937+00:00
-- url     : https://prove2.me/theorems/359438f1-05ab-5e0d-9074-75f53295d1d8
-- title:
--   Auto: sq integral weighted le
-- statement:
--   Weighted Cauchy-Schwarz on `[0,1]`: `(∫ w g)^2 ≤ (∫ w) (∫ w g^2)` for a nonnegative
--   weight `w`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1162-L1208
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1162-L1208

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.sq_integral_weighted_le {w g : ℝ → ℝ} (hw : Continuous w) (hg : Continuous g)
    (hw0 : ∀ θ, 0 ≤ w θ) :
    (∫ θ in (0:ℝ)..1, w θ * g θ) ^ 2
      ≤ (∫ θ in (0:ℝ)..1, w θ) * ∫ θ in (0:ℝ)..1, w θ * g θ ^ 2 := by sorry
