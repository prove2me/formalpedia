-- Prove2me | solution 1 for DeGiorgi.lintegral_rpow_norm_eq_eLpNorm_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:08:29.216915+00:00
-- url     : https://prove2.me/submissions/55350234-9f2c-4404-bb5f-6dbf37080f63

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → F} :
    ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  let pnn : ℝ≥0 := Real.toNNReal p
  have hpnn0 : pnn ≠ 0 := by
    intro hzero
    have hp_nonpos : p ≤ 0 := Real.toNNReal_eq_zero.mp hzero
    linarith
  have hpnn_real : (pnn : ℝ) = p := by
    simp [pnn, Real.toNNReal_of_nonneg (le_of_lt hp)]
  have hpnn_enn : (pnn : ℝ≥0∞) = ENNReal.ofReal p := by
    change (Real.toNNReal p : ℝ≥0∞) = ENNReal.ofReal p
    rfl
  calc
    ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ
      = ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ (pnn : ℝ) ∂μ := by simp [hpnn_real]
    _ = eLpNorm f (pnn : ℝ≥0∞) μ ^ (pnn : ℝ) := by
      simpa using
        (MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := pnn) hpnn0).symm
    _ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by simp [hpnn_real, hpnn_enn]
end DeGiorgi
