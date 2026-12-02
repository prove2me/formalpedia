-- Prove2me | solution 1 for DeGiorgi.weighted_pointwise_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:08:01.083939+00:00
-- url     : https://prove2.me/submissions/45563898-57c9-448a-a0b1-f4e1599f7b90

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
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
namespace DeGiorgi
theorem _root_.solution
    {Λ η ζ ψ ψd Q M : ℝ}
    (hΛ : 0 < Λ) (hψd : 0 < ψd)
    (hcoeff : |M| ^ 2 ≤ Λ * Q) :
    2 * η * |ψ| * ζ * |M| ≤
      (1 / 2 : ℝ) * η ^ 2 * ψd * Q + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by
  let a : ℝ := η * |M| * Real.sqrt ψd / Real.sqrt (2 * Λ)
  let b : ℝ := Real.sqrt (2 * Λ) * ζ * |ψ| / Real.sqrt ψd
  have hyoung : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have hsqrtΛ_pos : 0 < Real.sqrt (2 * Λ) := by
    apply Real.sqrt_pos.2
    positivity
  have hsqrtΛ_ne : Real.sqrt (2 * Λ) ≠ 0 := hsqrtΛ_pos.ne'
  have hsqrtψd_pos : 0 < Real.sqrt ψd := Real.sqrt_pos.2 hψd
  have hsqrtψd_ne : Real.sqrt ψd ≠ 0 := hsqrtψd_pos.ne'
  have hsqrtΛ_sq : (Real.sqrt (2 * Λ)) ^ 2 = 2 * Λ := by
    rw [Real.sq_sqrt]
    positivity
  have hsqrtψd_sq : (Real.sqrt ψd) ^ 2 = ψd := by
    rw [Real.sq_sqrt hψd.le]
  have ha_sq :
      a ^ 2 = η ^ 2 * |M| ^ 2 * ψd / (2 * Λ) := by
    dsimp [a]
    rw [div_pow, mul_pow, mul_pow, hsqrtψd_sq, hsqrtΛ_sq]
  have hb_sq :
      b ^ 2 = 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by
    dsimp [b]
    rw [div_pow, mul_pow, mul_pow, hsqrtΛ_sq, hsqrtψd_sq]
    ring
  have hcoeff' :
      η ^ 2 * |M| ^ 2 * ψd / (2 * Λ) ≤ (1 / 2 : ℝ) * η ^ 2 * ψd * Q := by
    have hmul :
        (η ^ 2 * ψd / (2 * Λ)) * (|M| ^ 2) ≤
          (η ^ 2 * ψd / (2 * Λ)) * (Λ * Q) := by
      refine mul_le_mul_of_nonneg_left hcoeff ?_
      positivity
    have hfac :
        (η ^ 2 * ψd / (2 * Λ)) * (Λ * Q) =
          (1 / 2 : ℝ) * η ^ 2 * ψd * Q := by
      field_simp [hΛ.ne']
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul.trans_eq hfac
  have hmain :
      2 * η * |ψ| * ζ * |M| ≤
        η ^ 2 * |M| ^ 2 * ψd / (2 * Λ) + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by
    have hconv : 2 * a * b = 2 * η * |ψ| * ζ * |M| := by
      dsimp [a, b]
      field_simp [hsqrtΛ_ne, hsqrtψd_ne]
    rwa [hconv, ha_sq, hb_sq] at hyoung
  have hsum :
      η ^ 2 * |M| ^ 2 * ψd / (2 * Λ) + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) ≤
        (1 / 2 : ℝ) * η ^ 2 * ψd * Q + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by
    nlinarith [hcoeff']
  exact hmain.trans hsum
end DeGiorgi
