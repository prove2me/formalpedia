-- Prove2me | solution 1 for DeGiorgi.moserRepresentative_small_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:10:18.895134+00:00
-- url     : https://prove2.me/submissions/65f206db-670e-4c57-9610-8f22f924b305

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_01.hex_87.Thm_DeGiorgi_moserRepresentative_mem_essInterval_on_smallBall
import Theorems.hex_26.hex_ff.Thm_DeGiorgi_C_harnack_le_C_holder_Moser
import Theorems.hex_29.hex_a3.Thm_DeGiorgi_C_harnack_nonneg
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_06.hex_1f.Thm_DeGiorgi_exists_moserDyadicRadius_near
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_4d.hex_70.Thm_DeGiorgi_moserDecayAlpha_le_one
import Theorems.hex_6b.hex_b7.Thm_DeGiorgi_moserDecayAlpha_pos
import Theorems.hex_58.hex_d7.Thm_DeGiorgi_moserDyadicRadius_eq_half_pow
import Theorems.hex_9b.hex_b3.Thm_DeGiorgi_moserDyadicRadius_le_quarter
import Theorems.hex_43.hex_79.Thm_DeGiorgi_moserDyadicRadius_pos
import Theorems.hex_cc.hex_6a.Thm_DeGiorgi_moserDyadicRadius_succ
import Theorems.hex_d3.hex_4f.Thm_DeGiorgi_moserDyadic_oscillation_bound
import Theorems.hex_a8.hex_36.Thm_DeGiorgi_moserHolderNorm_nonneg
import Theorems.hex_54.hex_c7.Thm_DeGiorgi_one_sub_moserDecayAlpha_le_two_rpow_neg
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
    {x y : E}
    (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hy : y ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hxy_ne : x ≠ y)
    (hsmall : ‖x - y‖ < (1 / 8 : ℝ)) :
    |moserRepresentative u x - moserRepresentative u y| ≤
      C_holder_Moser d * moserHolderNorm A u p₀ * ‖x - y‖ ^ moserDecayAlpha A := by
  let α : ℝ := moserDecayAlpha A
  let N : ℝ := moserHolderNorm A u p₀
  have hα_pos : 0 < α := by
    simpa [α] using moserDecayAlpha_pos (d := d) A
  have hα_nonneg : 0 ≤ α := hα_pos.le
  have hα_le : α ≤ 1 := by
    simpa [α] using moserDecayAlpha_le_one (d := d) hd A
  have hN_nonneg : 0 ≤ N := by
    simpa [N] using moserHolderNorm_nonneg (d := d) A hp₀
  have hC_nonneg : 0 ≤ C_holder_Moser d := by
    exact le_trans (C_harnack_nonneg (d := d) hd) (C_harnack_le_C_holder_Moser (d := d))
  have hdist_pos : 0 < ‖x - y‖ := by
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne)
  rcases exists_moserDyadicRadius_near
      hdist_pos (by linarith : ‖x - y‖ ≤ (1 / 4 : ℝ)) with
    ⟨n, hn_lower, hn_upper⟩
  have hdist_lt_r1 : ‖x - y‖ < moserDyadicRadius 1 := by
    change ‖x - y‖ < (1 / 4 : ℝ) / (2 : ℝ) ^ (1 : ℕ)
    norm_num [moserDyadicRadius] at hsmall ⊢
    exact hsmall
  cases n with
  | zero =>
      exfalso
      exact (not_lt_of_ge (le_of_lt hdist_lt_r1)) hn_lower
  | succ m =>
      have hy_ball : y ∈ Metric.ball x (moserDyadicRadius m) := by
        refine Metric.mem_ball.2 ?_
        have hrad_lt : moserDyadicRadius (m + 1) < moserDyadicRadius m := by
          rw [moserDyadicRadius_succ]
          nlinarith [moserDyadicRadius_pos (n := m)]
        have hxy_lt : ‖x - y‖ < moserDyadicRadius m :=
          lt_of_le_of_lt hn_upper hrad_lt
        simpa [dist_eq_norm, norm_sub_rev] using hxy_lt
      have hx_int :
          moserDyadicEssInf u x m ≤ dyadicBallAverageLimit u x (1 / 4 : ℝ) ∧
            dyadicBallAverageLimit u x (1 / 4 : ℝ) ≤ moserDyadicEssSup u x m := by
        simpa [moserDyadicEssInf, moserDyadicEssSup, ballMeasure] using
          (moserRepresentative_mem_essInterval_on_smallBall
            (d := d) hd A hp₀ hsol hInt hx
            (r := moserDyadicRadius m)
            (moserDyadicRadius_pos (n := m))
            (moserDyadicRadius_le_quarter (n := m))
            hx (Metric.mem_ball_self (moserDyadicRadius_pos (n := m))))
      have hy_int :
          moserDyadicEssInf u x m ≤ dyadicBallAverageLimit u y (1 / 4 : ℝ) ∧
            dyadicBallAverageLimit u y (1 / 4 : ℝ) ≤ moserDyadicEssSup u x m := by
        simpa [moserDyadicEssInf, moserDyadicEssSup, ballMeasure] using
          (moserRepresentative_mem_essInterval_on_smallBall
            (d := d) hd A hp₀ hsol hInt hx
            (r := moserDyadicRadius m)
            (moserDyadicRadius_pos (n := m))
            (moserDyadicRadius_le_quarter (n := m))
            hy hy_ball)
      have hinterval :
          |moserRepresentative u x - moserRepresentative u y|
            ≤ moserDyadicEssSup u x m - moserDyadicEssInf u x m := by
        rcases hx_int with ⟨hx_lo, hx_hi⟩
        rcases hy_int with ⟨hy_lo, hy_hi⟩
        have hup :
            dyadicBallAverageLimit u x (1 / 4 : ℝ) -
                dyadicBallAverageLimit u y (1 / 4 : ℝ) ≤
              moserDyadicEssSup u x m - moserDyadicEssInf u x m := by
          linarith
        have hlo :
            -(moserDyadicEssSup u x m - moserDyadicEssInf u x m) ≤
              dyadicBallAverageLimit u x (1 / 4 : ℝ) -
                dyadicBallAverageLimit u y (1 / 4 : ℝ) := by
          linarith
        have habs :
            |dyadicBallAverageLimit u x (1 / 4 : ℝ) -
                dyadicBallAverageLimit u y (1 / 4 : ℝ)|
              ≤ moserDyadicEssSup u x m - moserDyadicEssInf u x m :=
          abs_le.mpr ⟨hlo, hup⟩
        have hvx : moserRepresentative u x = dyadicBallAverageLimit u x (1 / 4 : ℝ) := by
          unfold moserRepresentative
          rw [if_pos hx]
        have hvy : moserRepresentative u y = dyadicBallAverageLimit u y (1 / 4 : ℝ) := by
          unfold moserRepresentative
          rw [if_pos hy]
        rw [hvx, hvy]
        exact habs
      have hosc :
          moserDyadicEssSup u x m - moserDyadicEssInf u x m ≤
            (1 - α) ^ m * ((C_holder_Moser d / 32) * N) := by
        simpa [α, N] using
          (moserDyadic_oscillation_bound
            (d := d) hd A hp₀ hsol hInt hx m)
      have hfac_nonneg : 0 ≤ 1 - α := by
        linarith
      have hfac_le :
          (1 - α) ^ m ≤ ((1 / 2 : ℝ) ^ ((m : ℝ) * α)) := by
        calc
          (1 - α) ^ m ≤ (((1 / 2 : ℝ) ^ α) ^ m) := by
            exact pow_le_pow_left₀ hfac_nonneg
              (one_sub_moserDecayAlpha_le_two_rpow_neg (d := d) hd A) m
          _ = (1 / 2 : ℝ) ^ ((m : ℝ) * α) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
            ring_nf
      have hhalfpow_le : (1 / 2 : ℝ) ^ (m : ℝ) ≤ 16 * ‖x - y‖ := by
        have hrad : ((1 / 2 : ℝ) ^ m) / 16 < ‖x - y‖ := by
          have htmp := hn_lower
          rw [moserDyadicRadius_eq_half_pow] at htmp
          have hrewrite :
              (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1 + 1) = ((1 / 2 : ℝ) ^ m) / 16 := by
            rw [pow_add, pow_add]
            norm_num
            ring
          rw [hrewrite] at htmp
          exact htmp
        rw [Real.rpow_natCast]
        nlinarith
      have hrpow_le :
          (1 / 2 : ℝ) ^ ((m : ℝ) * α) ≤ (16 * ‖x - y‖) ^ α := by
        have htmp :
            ((1 / 2 : ℝ) ^ (m : ℝ)) ^ α ≤ (16 * ‖x - y‖) ^ α := by
          exact Real.rpow_le_rpow (by positivity) hhalfpow_le hα_nonneg
        have hpow_eq : ((1 / 2 : ℝ) ^ (m : ℝ)) ^ α = (1 / 2 : ℝ) ^ ((m : ℝ) * α) := by
          symm
          rw [← Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        rw [← hpow_eq]
        exact htmp
      have h16pow_le : (16 * ‖x - y‖) ^ α ≤ 16 * ‖x - y‖ ^ α := by
        have hpow16 : (16 : ℝ) ^ α ≤ 16 := by
          calc
            (16 : ℝ) ^ α ≤ (16 : ℝ) ^ (1 : ℝ) := by
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hα_le
            _ = 16 := by rw [Real.rpow_one]
        have hpow_nonneg : 0 ≤ ‖x - y‖ ^ α := by
          exact Real.rpow_nonneg (norm_nonneg _) _
        calc
          (16 * ‖x - y‖) ^ α = (16 : ℝ) ^ α * ‖x - y‖ ^ α := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
          _ ≤ 16 * ‖x - y‖ ^ α := by
            exact mul_le_mul_of_nonneg_right hpow16 hpow_nonneg
      have hfactor :
          (1 - α) ^ m ≤ 16 * ‖x - y‖ ^ α := by
        exact le_trans hfac_le (le_trans hrpow_le h16pow_le)
      have hosc_final :
          moserDyadicEssSup u x m - moserDyadicEssInf u x m ≤
            C_holder_Moser d * N * ‖x - y‖ ^ α := by
        have hmul :
            (1 - α) ^ m * ((C_holder_Moser d / 32) * N) ≤
              (16 * ‖x - y‖ ^ α) * ((C_holder_Moser d / 32) * N) := by
          exact mul_le_mul_of_nonneg_right hfactor (by nlinarith [hC_nonneg, hN_nonneg])
        calc
          moserDyadicEssSup u x m - moserDyadicEssInf u x m
              ≤ (1 - α) ^ m * ((C_holder_Moser d / 32) * N) := hosc
          _ ≤ (16 * ‖x - y‖ ^ α) * ((C_holder_Moser d / 32) * N) := hmul
          _ ≤ C_holder_Moser d * N * ‖x - y‖ ^ α := by
                nlinarith [hC_nonneg, hN_nonneg, Real.rpow_nonneg (norm_nonneg (x - y)) α]
      have hfinal :
          |moserRepresentative u x - moserRepresentative u y|
            ≤ C_holder_Moser d * N * ‖x - y‖ ^ α := by
        exact le_trans hinterval hosc_final
      simpa [N, α] using hfinal
end DeGiorgi
