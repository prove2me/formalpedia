-- Prove2me | solution 1 for DeGiorgi.superExactFwd_shiftPow_integrableOn_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:07:39.069811+00:00
-- url     : https://prove2.me/submissions/002bbece-488e-4ce3-8f50-5e35832193b7

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_db.hex_89.Thm_DeGiorgi_superExactShiftPow_nonneg
import Theorems.hex_07.hex_bd.Thm_DeGiorgi_superExactShiftPow_comp_aemeasurable
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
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
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {ε p s : ℝ}
    (hε : 0 < ε) (hp : 0 < p) (hp1 : p < 1) (_hs : 0 < s)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) s, 0 < u x)
    (hu : MemW1pWitness 2 u (Metric.ball (0 : E) s))
    (hpInt : IntegrableOn (fun x => |u x| ^ p) (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => superExactShiftPow ε p (u x))
      (Metric.ball (0 : E) s) volume := by
  let Ω : Set E := Metric.ball (0 : E) s
  have hconst_int : IntegrableOn (fun _ : E => ε ^ p) Ω volume := by
    exact integrableOn_const (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := s)).ne
  have hsum_int :
      Integrable (fun x => ε ^ p + |u x| ^ p) (volume.restrict Ω) := by
    exact (hconst_int.integrable.add hpInt.integrable).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  refine Integrable.mono' hsum_int ?_ ?_
  · exact
      (superExactShiftPow_comp_aemeasurable
        (Ω := Ω) (u := u) (ε := ε) (a := p) hε hu).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hux : 0 < u x := hu_pos x hx
    have hfx_nonneg : 0 ≤ superExactShiftPow ε p (u x) :=
      superExactShiftPow_nonneg (ε := ε) (a := p) hε
    have hrhs_nonneg : 0 ≤ ε ^ p + |u x| ^ p := by
      exact add_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hbound :
        superExactShiftPow ε p (u x) ≤ ε ^ p + |u x| ^ p := by
      rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := p) hε hux.le]
      have hsubadd :=
        Real.rpow_add_le_add_rpow hε.le hux.le hp.le hp1.le
      simpa [abs_of_pos hux] using hsubadd
    simpa [Real.norm_eq_abs, abs_of_nonneg hfx_nonneg, abs_of_nonneg hrhs_nonneg] using hbound
end DeGiorgi
