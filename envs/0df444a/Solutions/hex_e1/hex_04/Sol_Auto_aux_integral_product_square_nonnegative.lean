-- Prove2me | solution 1 for Auto.aux_integral_product_square_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:58:56.871833+00:00
-- url     : https://prove2.me/submissions/ef04c2fd-1aec-42bb-b326-33df7f99b21a

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    (a : P → ℝ → ℝ)
    (hH : Integrable (fun q : P × (ℝ × ℝ) =>
      a q.1 q.2.1 * a q.1 q.2.2) (μ.prod volume)) :
    0 ≤ ∫ q : P × (ℝ × ℝ), a q.1 q.2.1 * a q.1 q.2.2 ∂(μ.prod volume) := by
  calc
    (∫ q : P × (ℝ × ℝ), a q.1 q.2.1 * a q.1 q.2.2 ∂(μ.prod volume)) =
        ∫ p : P, ∫ q : ℝ × ℝ, a p q.1 * a p q.2 ∂(volume : Measure (ℝ × ℝ)) ∂μ := by
          simpa only [Measure.volume_eq_prod] using
            (integral_prod (fun q : P × (ℝ × ℝ) => a q.1 q.2.1 * a q.1 q.2.2) hH)
    _ = ∫ p : P, (∫ r : ℝ, a p r) ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with p
          rw [show (∫ q : ℝ × ℝ, a p q.1 * a p q.2 ∂(volume : Measure (ℝ × ℝ))) =
              (∫ r : ℝ, a p r) * ∫ r : ℝ, a p r by
            simpa only [Measure.volume_eq_prod] using integral_prod_mul (a p) (a p)]
          ring
    _ ≥ 0 := integral_nonneg fun p => sq_nonneg _
end Auto
