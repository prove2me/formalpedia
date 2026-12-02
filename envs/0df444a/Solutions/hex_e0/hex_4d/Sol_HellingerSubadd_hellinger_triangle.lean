-- Prove2me | solution 1 for HellingerSubadd.hellinger_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:36:14.596733+00:00
-- url     : https://prove2.me/submissions/4920dcc8-0b85-486c-a648-3fdac9073f33

import Mathlib
import Definitions.hex_5d.hex_ee.Def_HellingerSubadd_hellinger

open MeasureTheory
open scoped ENNReal

private noncomputable def amp {α : Type*} [MeasurableSpace α] (μ τ : Measure α) (x : α) : ℝ :=
  Real.sqrt (μ.rnDeriv τ x).toReal

private theorem meas_amp {α : Type*} [MeasurableSpace α] (μ τ : Measure α) :
    Measurable (amp μ τ) :=
  (Measure.measurable_rnDeriv μ τ).ennreal_toReal.sqrt

private theorem amp_L2 {α : Type*} [MeasurableSpace α] (μ τ : Measure α)
    [IsFiniteMeasure μ] : MemLp (amp μ τ) 2 τ := by
  rw [memLp_two_iff_integrable_sq (meas_amp μ τ).aestronglyMeasurable]
  have he : (fun x => amp μ τ x ^ 2) = fun x => (μ.rnDeriv τ x).toReal := by
    funext x
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  rw [he]
  exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ τ).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top μ τ).ne

private theorem hellingerSq_dom {α : Type*} [MeasurableSpace α]
    (μ ν τ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (h : μ + ν ≪ τ) :
    HellingerSubadd.hellingerSq μ ν =
      ∫⁻ x, ENNReal.ofReal ((amp μ τ x - amp ν τ x) ^ 2) ∂τ := by
  let σ := μ + ν
  have hμ : μ ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let f : α → ℝ≥0∞ := fun x => ENNReal.ofReal ((amp μ σ x - amp ν σ x) ^ 2)
  have hf : Measurable f := ((meas_amp μ σ).sub (meas_amp ν σ) |>.pow_const 2).ennreal_ofReal
  change (∫⁻ x, f x ∂σ) = _
  rw [← lintegral_rnDeriv_mul h hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := τ) hμ, Measure.rnDeriv_mul_rnDeriv (κ := τ) hν,
    Measure.rnDeriv_ne_top σ τ] with x hx hy hz
  change μ.rnDeriv σ x * σ.rnDeriv τ x = μ.rnDeriv τ x at hx
  change ν.rnDeriv σ x * σ.rnDeriv τ x = ν.rnDeriv τ x at hy
  dsimp [f, amp]
  rw [← hx, ← hy, ENNReal.toReal_mul, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
  calc
    _ = ENNReal.ofReal ((σ.rnDeriv τ x).toReal *
        (Real.sqrt (μ.rnDeriv σ x).toReal - Real.sqrt (ν.rnDeriv σ x).toReal) ^ 2) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz]
    _ = _ := by
      congr 1
      rw [← sub_mul, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      ring

private theorem hellinger_lp {α : Type*} [MeasurableSpace α]
    (μ ν τ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (h : μ + ν ≪ τ) :
    HellingerSubadd.hellinger μ ν = lpNorm (amp μ τ - amp ν τ) 2 τ := by
  have hm := ((amp_L2 μ τ).sub (amp_L2 ν τ)).aestronglyMeasurable
  rw [HellingerSubadd.hellinger, hellingerSq_dom μ ν τ h,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  have he : (∫ x, ‖(amp μ τ - amp ν τ) x‖ ^ (2 : ℝ≥0∞).toReal ∂τ) =
      (∫⁻ x, ENNReal.ofReal ((amp μ τ x - amp ν τ x) ^ 2) ∂τ).toReal := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg _) (hm.pow 2)
  rw [he, Real.sqrt_eq_rpow]
  norm_num

theorem solution {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    HellingerSubadd.hellinger μ ν ≤ HellingerSubadd.hellinger μ ρ + HellingerSubadd.hellinger ρ ν := by
  let τ := (μ + ν) + ρ
  have h1 : μ + ν ≪ τ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have h2 : μ + ρ ≪ τ := Measure.absolutelyContinuous_of_le (show μ + ρ ≤ (μ + ν) + ρ from add_le_add (Measure.le_add_right le_rfl) le_rfl)
  have h3 : ρ + ν ≪ τ := Measure.absolutelyContinuous_of_le
    (by rw [add_comm ρ ν]; exact add_le_add (Measure.le_add_left le_rfl) le_rfl)
  rw [hellinger_lp μ ν τ h1, hellinger_lp μ ρ τ h2, hellinger_lp ρ ν τ h3]
  have hsum : amp μ τ - amp ν τ = (amp μ τ - amp ρ τ) + (amp ρ τ - amp ν τ) := by abel
  rw [hsum]
  exact lpNorm_add_le ((amp_L2 μ τ).sub (amp_L2 ρ τ)) (by norm_num)
#print axioms solution
