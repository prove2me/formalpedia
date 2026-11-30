-- Prove2me | Theorems.hex_1a.hex_2d.Thm_Auto_sq_integral_mul_le
-- name    : Auto.sq_integral_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:54:42.209083+00:00
-- url     : https://prove2.me/theorems/1a2d7da8-b2fc-5ad5-9f98-37a68606b3a3
-- title:
--   Auto: sq integral mul le
-- statement:
--   Cauchy-Schwarz for real Bochner integrals, by the discriminant of a nonnegative
--   quadratic.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1371-L1411
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1371-L1411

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

theorem Auto.sq_integral_mul_le {μ : Measure α} {F G : α → ℝ}
    (hF : Integrable (fun x ↦ F x ^ 2) μ) (hG : Integrable (fun x ↦ G x ^ 2) μ)
    (hFG : Integrable (fun x ↦ F x * G x) μ) :
    (∫ x, F x * G x ∂μ) ^ 2 ≤ (∫ x, F x ^ 2 ∂μ) * ∫ x, G x ^ 2 ∂μ := by sorry
