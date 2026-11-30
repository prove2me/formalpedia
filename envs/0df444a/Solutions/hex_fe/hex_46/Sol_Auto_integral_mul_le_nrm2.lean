-- Prove2me | solution 1 for Auto.integral_mul_le_nrm2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:28.984029+00:00
-- url     : https://prove2.me/submissions/76d365f0-8a55-4e53-9307-18b954a46b9d

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_1a.hex_2d.Thm_Auto_sq_integral_mul_le
public import Theorems.hex_dc.hex_10.Thm_Auto_nrm2_nonneg
public import Theorems.hex_c8.hex_6d.Thm_Auto_nrm2_sq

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
namespace Auto
theorem _root_.solution {μ : Measure α} {a b : α → ℝ}
    (ha : Integrable (fun x ↦ a x ^ 2) μ) (hb : Integrable (fun x ↦ b x ^ 2) μ)
    (hab : Integrable (fun x ↦ a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ≤ nrm2 μ a * nrm2 μ b := by
  have hCS := sq_integral_mul_le ha hb hab
  rw [← nrm2_sq μ a, ← nrm2_sq μ b] at hCS
  have hsq : (∫ x, a x * b x ∂μ) ^ 2 ≤ (nrm2 μ a * nrm2 μ b) ^ 2 := by
    calc (∫ x, a x * b x ∂μ) ^ 2 ≤ nrm2 μ a ^ 2 * nrm2 μ b ^ 2 := hCS
      _ = (nrm2 μ a * nrm2 μ b) ^ 2 := by ring
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (mul_nonneg (nrm2_nonneg μ a) (nrm2_nonneg μ b))] at h
  exact (le_abs_self _).trans h
end Auto
