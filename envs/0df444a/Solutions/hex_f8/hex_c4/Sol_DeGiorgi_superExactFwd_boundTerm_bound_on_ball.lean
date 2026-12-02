-- Prove2me | solution 1 for DeGiorgi.superExactFwd_boundTerm_bound_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:14:52.261471+00:00
-- url     : https://prove2.me/submissions/52b0197d-045e-4623-bc88-9f6e4b786930

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_db.hex_89.Thm_DeGiorgi_superExactShiftPow_nonneg
import Theorems.hex_e3.hex_97.Thm_DeGiorgi_superExactFwd_test_deriv_neg_pos
import Theorems.hex_07.hex_bd.Thm_DeGiorgi_superExactShiftPow_comp_aemeasurable
import Theorems.hex_db.hex_f1.Thm_DeGiorgi_superExactFwd_shiftPow_integrableOn_ball
import Theorems.hex_80.hex_dd.Thm_DeGiorgi_superExactFwd_boundTerm_pointwise
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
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
    {u η : E → ℝ} {ε p s Cη : ℝ}
    (hε : 0 < ε) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) s, 0 < u x)
    (hu : MemW1pWitness 2 u (Metric.ball (0 : E) s))
    (hpInt : IntegrableOn (fun x => |u x| ^ p) (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hCη_nonneg : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη) :
    ∫ x in Metric.ball (0 : E) s,
        ‖fderiv ℝ η x‖ ^ 2 *
          (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
            (-(deriv (superExactShiftReg ε (p - 1)) (u x)))) ∂volume ≤
      (Cη ^ 2 / (1 - p)) * ∫ x in Metric.ball (0 : E) s,
        superExactShiftPow ε p (u x) ∂volume := by
  let Ω : Set E := Metric.ball (0 : E) s
  have hpow_int :
      IntegrableOn (fun x => superExactShiftPow ε p (u x)) Ω volume :=
    superExactFwd_shiftPow_integrableOn_ball (u := u) (ε := ε) (p := p) (s := s)
      hε hp hp1 hs hu_pos hu hpInt
  have hlhs_aemeas :
      AEMeasurable
        (fun x => ‖fderiv ℝ η x‖ ^ 2 *
          (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
            (-(deriv (superExactShiftReg ε (p - 1)) (u x)))))
        (volume.restrict Ω) := by
    have hgrad_aemeas :
        AEMeasurable (fun x => ‖fderiv ℝ η x‖) (volume.restrict Ω) := by
      exact (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.aemeasurable
    have hpow_aemeas :
        AEMeasurable (fun x => superExactShiftPow ε (p - 1) (u x)) (volume.restrict Ω) := by
      exact
        superExactShiftPow_comp_aemeasurable
          (Ω := Ω) (u := u) (ε := ε) (a := p - 1) hε hu
    have hderiv_aemeas :
        AEMeasurable
          (fun x => deriv (superExactShiftReg ε (p - 1)) (u x))
          (volume.restrict Ω) := by
      have h1 : ContDiff ℝ 1 (superExactShiftReg ε (p - 1)) :=
        (superExactShiftReg_contDiff (ε := ε) (a := p - 1) hε).of_le (by simp)
      exact
        h1.continuous_deriv_one.measurable.comp_aemeasurable
          hu.memLp.aestronglyMeasurable.aemeasurable
    exact
      (hgrad_aemeas.pow aemeasurable_const).mul
        ((hpow_aemeas.norm.pow aemeasurable_const).div (hderiv_aemeas.neg))
  have hlhs_int :
      Integrable
        (fun x => ‖fderiv ℝ η x‖ ^ 2 *
          (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
            (-(deriv (superExactShiftReg ε (p - 1)) (u x)))))
        (volume.restrict Ω) := by
    refine Integrable.mono' (hpow_int.const_mul (Cη ^ 2 / (1 - p))) hlhs_aemeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hux : 0 < u x := hu_pos x hx
    have hle :=
      superExactFwd_boundTerm_pointwise
        (u := u) (η := η) (ε := ε) (p := p) (Cη := Cη) (x := x)
        hε hp hp1 hCη_nonneg hη_grad_bound hux
    have hlhs_nonneg :
        0 ≤ ‖fderiv ℝ η x‖ ^ 2 *
          (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
            (-(deriv (superExactShiftReg ε (p - 1)) (u x)))) := by
      have hψd_pos :
          0 < -(deriv (superExactShiftReg ε (p - 1)) (u x)) :=
        superExactFwd_test_deriv_neg_pos (ε := ε) (p := p) hε hp hp1 hux
      exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hψd_pos.le)
    have hrhs_nonneg :
        0 ≤ (Cη ^ 2 / (1 - p)) * superExactShiftPow ε p (u x) := by
      exact mul_nonneg
        (div_nonneg (sq_nonneg _) (by linarith : 0 ≤ 1 - p))
        (superExactShiftPow_nonneg (ε := ε) (a := p) hε)
    have hle_norm :
        ‖‖fderiv ℝ η x‖ ^ 2 *
            (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
              (-(deriv (superExactShiftReg ε (p - 1)) (u x))))‖ ≤
          (Cη ^ 2 / (1 - p)) * superExactShiftPow ε p (u x) := by
      rw [Real.norm_of_nonneg hlhs_nonneg]
      exact hle
    exact hle_norm
  have hmono :
      ∫ x, ‖fderiv ℝ η x‖ ^ 2 *
          (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
            (-(deriv (superExactShiftReg ε (p - 1)) (u x))))
          ∂(volume.restrict Ω) ≤
        ∫ x, (Cη ^ 2 / (1 - p)) * superExactShiftPow ε p (u x)
          ∂(volume.restrict Ω) := by
    refine integral_mono_ae hlhs_int (hpow_int.const_mul (Cη ^ 2 / (1 - p))) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hux : 0 < u x := hu_pos x hx
    have hψd_pos :
        0 < -(deriv (superExactShiftReg ε (p - 1)) (u x)) :=
      superExactFwd_test_deriv_neg_pos (ε := ε) (p := p) hε hp hp1 hux
    have hpow_nonneg :
        0 ≤ superExactShiftPow ε (p - 1) (u x) :=
      superExactShiftPow_nonneg (ε := ε) (a := p - 1) hε
    simpa [abs_of_nonneg hpow_nonneg, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      using
        (superExactFwd_boundTerm_pointwise
          (u := u) (η := η) (ε := ε) (p := p) (Cη := Cη) (x := x)
          hε hp hp1 hCη_nonneg hη_grad_bound hux)
  calc
    ∫ x in Ω, ‖fderiv ℝ η x‖ ^ 2 *
        (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
          (-(deriv (superExactShiftReg ε (p - 1)) (u x)))) ∂volume
        = ∫ x, ‖fderiv ℝ η x‖ ^ 2 *
            (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
              (-(deriv (superExactShiftReg ε (p - 1)) (u x))))
            ∂(volume.restrict Ω) := by
            rfl
    _ ≤ ∫ x, (Cη ^ 2 / (1 - p)) * superExactShiftPow ε p (u x)
          ∂(volume.restrict Ω) := hmono
    _ = (Cη ^ 2 / (1 - p)) * ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume := by
          simp [Ω, integral_const_mul]
end DeGiorgi
