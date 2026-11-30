-- Prove2me | solution 1 for Auto.aux_abs_integral_mul_le_holder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:18:45.609228+00:00
-- url     : https://prove2.me/submissions/5fbc8897-0328-4d50-b1bc-7518c661c55d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p q : ℝ} (hpq : p.HolderConjugate q) (f g : α → ℝ)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    |∫ x, f x * g x ∂μ| ≤
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) := by
  calc
    |∫ x, f x * g x ∂μ| ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) *
        (∫ x, ‖g x‖ ^ q ∂μ) ^ (1 / q) :=
      integral_mul_norm_le_Lp_mul_Lq hpq hf hg
    _ = (∫ x, |f x| ^ p ∂μ) ^ (1 / p) *
        (∫ x, |g x| ^ q ∂μ) ^ (1 / q) := by
      simp only [Real.norm_eq_abs]
end Auto
