-- Prove2me | solution 1 for DeGiorgi.pointwise_le_of_ae_le_on_ball_inter_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:57:49.445823+00:00
-- url     : https://prove2.me/submissions/f28ab270-2d32-4746-9c61-24fc7be3484a

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u v : E → ℝ} {c x : E} {r M : ℝ}
    (hx_half : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hx_ball : x ∈ Metric.ball c r)
    (hv_cont : ContinuousOn v (Metric.ball (0 : E) (1 / 2 : ℝ)))
    (hvu : v =ᵐ[μ1] u)
    (hu_le : ∀ᵐ z ∂ ballMeasure c r, u z ≤ M) :
    v x ≤ M := by
  let s : Set E := Metric.ball c r ∩ Metric.ball (0 : E) (1 / 2 : ℝ)
  have hs_open : IsOpen s := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hs_subset_half : s ⊆ Metric.ball (0 : E) (1 / 2 : ℝ) := by
    intro z hz
    exact hz.2
  have hs_subset_ball : s ⊆ Metric.ball c r := by
    intro z hz
    exact hz.1
  have hs_subset_unit : s ⊆ Metric.ball (0 : E) 1 := by
    intro z hz
    exact Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz.2
  have hx : x ∈ s := ⟨hx_ball, hx_half⟩
  let w : E → ℝ := fun z => max (v z - M) 0
  have hw_cont : ContinuousOn w s := by
    simpa [w] using
      (((hv_cont.mono hs_subset_half).sub continuousOn_const).sup continuousOn_const)
  have hvu_s : v =ᵐ[volume.restrict s] u :=
    ae_restrict_of_ae_restrict_of_subset hs_subset_unit hvu
  have hu_le_s : ∀ᵐ z ∂ volume.restrict s, u z ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hs_subset_ball hu_le
  have hw_ae : w =ᵐ[volume.restrict s] fun _ => (0 : ℝ) := by
    filter_upwards [hvu_s, hu_le_s] with z hz_eq hz_le
    simp [w, hz_eq, hz_le]
  have hs_reg : s ⊆ closure (interior s) := by
    simpa [hs_open.interior_eq] using (subset_closure : s ⊆ closure s)
  have hw_eq : Set.EqOn w (fun _ => (0 : ℝ)) s :=
    MeasureTheory.Measure.eqOn_of_ae_eq (μ := volume) hw_ae hw_cont continuousOn_const hs_reg
  have hmax0 : max (v x - M) 0 = 0 := by
    simpa [w] using hw_eq hx
  have hle0 : v x - M ≤ 0 := by
    simpa [hmax0] using (le_max_left (v x - M) (0 : ℝ))
  linarith
end DeGiorgi
