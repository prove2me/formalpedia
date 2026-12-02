-- Prove2me | solution 1 for DeGiorgi.riesz_kernel_L1_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:42:56.360338+00:00
-- url     : https://prove2.me/submissions/a01ffdeb-2a18-491a-af02-6052df09b38d

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Theorems.hex_1d.hex_47.Thm_DeGiorgi_integral_norm_rpow_neg_ball
import Theorems.hex_0e.hex_54.Thm_DeGiorgi_riesz_kernel_integrable

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {R : ℝ} (hR : 0 < R) (x : E) (hx : x ∈ Metric.ball (0 : E) R) :
    ∫ y in Metric.ball (0 : E) R,
      ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume ≤
    ↑d * (volume (Metric.ball (0 : E) 1)).toReal * (2 * R) := by
  have hx_dist : dist x 0 < R := Metric.mem_ball.mp hx
  have hBsub : Metric.ball (0 : E) R ⊆ Metric.ball x (2 * R) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
      _ < R + R := by rw [dist_comm] at hx_dist; linarith [Metric.mem_ball.mp hy]
      _ = 2 * R := by ring
  calc ∫ y in Metric.ball (0 : E) R, ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume
      ≤ ∫ z in Metric.ball (0 : E) (2 * R), ‖z‖ ^ (1 - (d : ℝ)) ∂volume := by
        have hmp := measurePreserving_add_right (volume : Measure E) x
        have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
        have hpre : (· + x) ⁻¹' Metric.ball x (2 * R) = Metric.ball (0 : E) (2 * R) := by
          ext z; simp [Metric.mem_ball]
        have htrans : ∫ y in Metric.ball x (2 * R), ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume =
            ∫ z in Metric.ball (0 : E) (2 * R), ‖z‖ ^ (1 - (d : ℝ)) ∂volume := by
          rw [← hmp.setIntegral_preimage_emb hemb, hpre]
          congr 1 with z
          show ‖x - (z + x)‖ ^ (1 - (d : ℝ)) = ‖z‖ ^ (1 - (d : ℝ))
          simp [norm_neg]
        have hinteg : IntegrableOn (fun y => ‖x - y‖ ^ (1 - (d : ℝ)))
            (Metric.ball x (2 * R)) volume := by
          have h2R : (0 : ℝ) < 2 * R := by linarith
          rw [← hmp.integrableOn_comp_preimage hemb, hpre]
          exact (riesz_kernel_integrable h2R).congr
            (ae_of_all _ (fun z => by
              show ‖z‖ ^ (1 - (d : ℝ)) = ‖x - (z + x)‖ ^ (1 - (d : ℝ))
              simp [norm_neg]))
        calc ∫ y in Metric.ball (0 : E) R, ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume
            ≤ ∫ y in Metric.ball x (2 * R), ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
              apply setIntegral_mono_set hinteg
              · exact ae_of_all _ (fun y => Real.rpow_nonneg (norm_nonneg _) _)
              · exact hBsub.eventuallyLE
          _ = ∫ z in Metric.ball (0 : E) (2 * R), ‖z‖ ^ (1 - (d : ℝ)) ∂volume := htrans
    _ = ↑d * (volume (Metric.ball (0 : E) 1)).toReal * (2 * R) := by
        exact integral_norm_rpow_neg_ball (by linarith)
end DeGiorgi
