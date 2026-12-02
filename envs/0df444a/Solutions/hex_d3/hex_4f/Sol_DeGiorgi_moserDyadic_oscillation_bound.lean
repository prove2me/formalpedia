-- Prove2me | solution 1 for DeGiorgi.moserDyadic_oscillation_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:04:14.796421+00:00
-- url     : https://prove2.me/submissions/fa17387c-b692-4b4c-9fae-d535e04c414f

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_6b.hex_b7.Thm_DeGiorgi_moserDecayAlpha_pos
import Theorems.hex_4d.hex_70.Thm_DeGiorgi_moserDecayAlpha_le_one
import Theorems.hex_a5.hex_f9.Thm_DeGiorgi_ae_abs_le_moserHolderNorm_on_smallBall
import Theorems.hex_aa.hex_43.Thm_DeGiorgi_moser_oscillation_decay_on_ball
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_7a.hex_b4.Thm_DeGiorgi_ae_abs_le_moserHolderNorm_on_quarterBall
import Theorems.hex_cd.hex_7a.Thm_DeGiorgi_essSup_le_of_ae_bdd
import Theorems.hex_02.hex_3e.Thm_DeGiorgi_le_essInf_of_ae_bdd
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_9b.hex_b3.Thm_DeGiorgi_moserDyadicRadius_le_quarter
import Theorems.hex_43.hex_79.Thm_DeGiorgi_moserDyadicRadius_pos
import Theorems.hex_cc.hex_6a.Thm_DeGiorgi_moserDyadicRadius_succ
import Theorems.hex_be.hex_19.Thm_DeGiorgi_restrict_ball_ne_zero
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
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    ∀ n : ℕ,
      moserDyadicEssSup u x n - moserDyadicEssInf u x n ≤
        (1 - moserDecayAlpha A) ^ n *
          ((C_holder_Moser d / 32) * moserHolderNorm A u p₀) := by
  intro n
  induction n with
  | zero =>
      have hae :
          ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
            |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
        ae_abs_le_moserHolderNorm_on_quarterBall
          (d := d) hd A hp₀ hsol hInt hx
      have hupper :
          ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
            u z ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
        filter_upwards [hae] with z hz
        exact (abs_le.mp hz).2
      have hlower :
          ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
            -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤ u z := by
        filter_upwards [hae] with z hz
        exact (abs_le.mp hz).1
      have hsup :
          moserDyadicEssSup u x 0 ≤
            (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
        have hμ_ne : ballMeasure x (1 / 4 : ℝ) ≠ 0 := by
          exact restrict_ball_ne_zero (c := x) (r := (1 / 4 : ℝ)) (by norm_num)
        simpa [moserDyadicEssSup, ballMeasure, moserDyadicRadius] using
          (essSup_le_of_ae_bdd
            (μ := ballMeasure x (1 / 4 : ℝ)) hμ_ne hlower hupper)
      have hinf :
          -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤
            moserDyadicEssInf u x 0 := by
        have hμ_ne : ballMeasure x (1 / 4 : ℝ) ≠ 0 := by
          exact restrict_ball_ne_zero (c := x) (r := (1 / 4 : ℝ)) (by norm_num)
        simpa [moserDyadicEssInf, ballMeasure, moserDyadicRadius] using
          (le_essInf_of_ae_bdd
            (μ := ballMeasure x (1 / 4 : ℝ)) hμ_ne hlower hupper)
      have hbase :
          moserDyadicEssSup u x 0 - moserDyadicEssInf u x 0 ≤
            (C_holder_Moser d / 32) * moserHolderNorm A u p₀ := by
        nlinarith
      simpa using hbase
  | succ n ihn =>
      have hstep :
          moserDyadicEssSup u x (n + 1) - moserDyadicEssInf u x (n + 1) ≤
            (1 - moserDecayAlpha A) *
              (moserDyadicEssSup u x n - moserDyadicEssInf u x n) := by
        have hu_bound :
            ∀ᵐ z ∂ ballMeasure x (moserDyadicRadius n),
              |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
          ae_abs_le_moserHolderNorm_on_smallBall
            (d := d) hd A hp₀ hsol hInt hx
            (r := moserDyadicRadius n)
            (moserDyadicRadius_pos (n := n))
            (moserDyadicRadius_le_quarter (n := n))
        have hdecay :=
          moser_oscillation_decay_on_ball
            (d := d) hd A hsol hx
            (r := moserDyadicRadius n)
            (moserDyadicRadius_pos (n := n))
            (moserDyadicRadius_le_quarter (n := n))
            ((C_holder_Moser d / 64) * moserHolderNorm A u p₀) hu_bound
        simpa [moserDyadicEssSup, moserDyadicEssInf, moserDyadicRadius_succ] using hdecay
      have hfac_nonneg : 0 ≤ 1 - moserDecayAlpha A := by
        have hα_le := moserDecayAlpha_le_one (d := d) hd A
        linarith [moserDecayAlpha_pos (d := d) A]
      have hmul :
          (1 - moserDecayAlpha A) *
              (moserDyadicEssSup u x n - moserDyadicEssInf u x n) ≤
            (1 - moserDecayAlpha A) *
              ((1 - moserDecayAlpha A) ^ n *
                ((C_holder_Moser d / 32) * moserHolderNorm A u p₀)) :=
        mul_le_mul_of_nonneg_left ihn hfac_nonneg
      calc
        moserDyadicEssSup u x (n + 1) - moserDyadicEssInf u x (n + 1)
            ≤ (1 - moserDecayAlpha A) *
                (moserDyadicEssSup u x n - moserDyadicEssInf u x n) := hstep
        _ ≤ (1 - moserDecayAlpha A) *
              ((1 - moserDecayAlpha A) ^ n *
                ((C_holder_Moser d / 32) * moserHolderNorm A u p₀)) := hmul
        _ = (1 - moserDecayAlpha A) ^ (n + 1) *
              ((C_holder_Moser d / 32) * moserHolderNorm A u p₀) := by
              rw [pow_succ]
              ring
end DeGiorgi
