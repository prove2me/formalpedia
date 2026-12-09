-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.continuousShiftIntegralBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:50:41.409603+00:00
-- url     : https://prove2.me/submissions/c7c91075-ef91-4fde-8962-8e36c96894d3

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (g ρ : ℝ → ℝ) (ε : ℝ)
    (hg : Continuous g) (hρ : Measurable ρ)
    (hI : IntegrableOn ρ (Ioo (0:ℝ) ε)) :
    (∀ y, IntegrableOn (fun t => ρ t*g (y+t)) (Ioo 0 ε)) ∧
    ∀ M : ℝ, (∀ z, ‖g z‖ ≤ M) → ∀ y,
      ‖∫ t in Ioo 0 ε, ρ t*g (y+t)‖ ≤ M*(∫ t in Ioo 0 ε, |ρ t|) := by
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) ε)
  have hc (y : ℝ) : Continuous (fun t => g (y+t)) := hg.comp (continuous_const.add continuous_id)
  have hI' (y : ℝ) : Integrable (fun t => ρ t*g (y+t)) V := by
    obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) ε)).exists_bound_of_continuousOn (hc y).continuousOn
    apply (hI.abs.mul_const B).mono' (hρ.mul (hc y).measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    change ‖ρ t*g (y+t)‖ ≤ |ρ t| * B
    rw [norm_mul,Real.norm_eq_abs (ρ t)]
    exact mul_le_mul_of_nonneg_left (hB t (Ioo_subset_Icc_self ht)) (abs_nonneg _)
  refine ⟨hI',?_⟩
  intro M hM y
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := integral_mono_ae (hI' y).norm (hI.abs.const_mul M)
    (Eventually.of_forall (fun t => by
      change ‖ρ t*g (y+t)‖ ≤ M*|ρ t|
      rw [norm_mul,Real.norm_eq_abs (ρ t),mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)))
  simpa only [integral_const_mul] using hi
