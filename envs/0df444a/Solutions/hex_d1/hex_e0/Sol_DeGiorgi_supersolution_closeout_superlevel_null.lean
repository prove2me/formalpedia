-- Prove2me | solution 1 for DeGiorgi.supersolution_closeout_superlevel_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:22:12.851432+00:00
-- url     : https://prove2.me/submissions/4c8ae626-10fb-4580-b842-ec9ac572db36

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
import Theorems.hex_bc.hex_53.Thm_DeGiorgi_supersolutionCloseoutExponent_tendsto_atTop
import Theorems.hex_12.hex_a3.Thm_DeGiorgi_supersolutionInvBoundPow_nonneg
import Theorems.hex_e2.hex_0b.Thm_DeGiorgi_supersolutionInvMajorant_rpow_half
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_3c.hex_43.Thm_DeGiorgi_moserExponentSeq_pos
import Theorems.hex_12.hex_a1.Thm_DeGiorgi_moserRadius_gt_half
import Theorems.hex_d2.hex_c1.Thm_DeGiorgi_one_le_moserChi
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
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hiter :
      ∀ n,
        IntegrableOn (fun x => |(u x)⁻¹| ^ moserExponentSeq d p₀ n)
          (Metric.ball (0 : E) (moserRadius n)) volume ∧
        superIterNormInv (d := d) (u := u) p₀ n ≤
          ((C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
            (1 / p₀)) *
            superIterNormInv (d := d) (u := u) p₀ 0)
    {c : ℝ}
    (hc :
      (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2) *
        ∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume) ^
          (1 / 2 : ℝ) < c) :
    (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))).real
      {x | c ≤ |(u x)⁻¹| ^ (p₀ / 2 : ℝ)} = 0 := by
  let Bhalf : Set E := Metric.ball (0 : E) (1 / 2 : ℝ)
  let μ : Measure E := volume.restrict Bhalf
  let f : E → ℝ := fun x => |(u x)⁻¹|
  let g : E → ℝ := fun x => f x ^ (p₀ / 2)
  let K : ℝ :=
    (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2) *
      ∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume) ^ (1 / 2 : ℝ)
  let S : Set E := {x | c ≤ g x}
  haveI : IsFiniteMeasure μ := by
    dsimp [μ, Bhalf]
    rw [isFiniteMeasure_restrict]
    exact measure_ne_top_of_subset Metric.ball_subset_closedBall
      (isCompact_closedBall (0 : E) (1 / 2 : ℝ)).measure_lt_top.ne
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact Real.rpow_nonneg (supersolutionInvBoundPow_nonneg (d := d) A) _
  have hc_pos : 0 < c := by linarith
  have hratio_nonneg : 0 ≤ K / c := by positivity
  have hratio_lt_one : K / c < 1 := by
    exact (div_lt_one hc_pos).2 hc
  have hq_tendsto :
      Filter.Tendsto (fun n : ℕ => 2 * moserChi d ^ n) Filter.atTop Filter.atTop :=
    supersolutionCloseoutExponent_tendsto_atTop (d := d) hd
  have hratio_tendsto :
      Filter.Tendsto (fun n : ℕ => (K / c) ^ (2 * moserChi d ^ n)) Filter.atTop (nhds 0) := by
    have hratio_gt_neg_one : -1 < K / c := by
      linarith
    exact (tendsto_rpow_atTop_of_base_lt_one (K / c) hratio_gt_neg_one hratio_lt_one).comp
      hq_tendsto
  have hmeasure_le :
      ∀ n : ℕ, μ.real S ≤ (K / c) ^ (2 * moserChi d ^ n) := by
    intro n
    let p_n : ℝ := moserExponentSeq d p₀ n
    let q_n : ℝ := 2 * moserChi d ^ n
    have hp_n_pos : 0 < p_n := by
      simpa [p_n] using moserExponentSeq_pos (d := d) hd hp₀ n
    have hq_n_nonneg : 0 ≤ q_n := by
      dsimp [q_n]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (pow_nonneg (le_of_lt (moserChi_pos (d := d) hd)) n)
    have hq_n_pos : 0 < q_n := by
      dsimp [q_n]
      exact mul_pos (by norm_num : (0 : ℝ) < 2)
        (pow_pos (moserChi_pos (d := d) hd) n)
    have hq_n_ge_two : 2 ≤ q_n := by
      dsimp [q_n]
      have hpow_ge : 1 ≤ moserChi d ^ n := by
        exact one_le_pow₀ (one_le_moserChi (d := d) hd)
      nlinarith
    have hBsub : Bhalf ⊆ Metric.ball (0 : E) (moserRadius n) := by
      exact Metric.ball_subset_ball (le_of_lt (moserRadius_gt_half n))
    have hf_nonneg : ∀ x, 0 ≤ f x := by
      intro x
      exact abs_nonneg ((u x)⁻¹)
    have hg_nonneg : ∀ x, 0 ≤ g x := by
      intro x
      dsimp [g]
      exact Real.rpow_nonneg (hf_nonneg x) _
    have hgq_eq :
        ∀ x, g x ^ q_n = f x ^ p_n := by
      intro x
      have hexp : (p₀ / 2) * q_n = p_n := by
        dsimp [q_n, p_n, moserExponentSeq]
        ring
      calc
        g x ^ q_n = f x ^ ((p₀ / 2) * q_n) := by
          dsimp [g]
          rw [← Real.rpow_mul (hf_nonneg x)]
        _ = f x ^ p_n := by rw [hexp]
    have hInt_half :
        IntegrableOn (fun x => g x ^ q_n) Bhalf volume := by
      have hInt_big :
          IntegrableOn (fun x => f x ^ p_n) Bhalf volume :=
        (hiter n).1.mono_set hBsub
      convert hInt_big using 1
      ext x
      exact hgq_eq x
    have hInt_mu : Integrable (fun x => g x ^ q_n) μ := hInt_half
    have hnonneg_ae : 0 ≤ᵐ[μ] fun x => g x ^ q_n := by
      exact Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hg_nonneg x) _
    have hmarkov :
        c ^ q_n * μ.real {x | c ^ q_n ≤ g x ^ q_n} ≤
          ∫ x, g x ^ q_n ∂μ := by
      simpa using
        (MeasureTheory.mul_meas_ge_le_integral_of_nonneg
          (μ := μ) hnonneg_ae hInt_mu (c ^ q_n))
    have hsubset :
        S ⊆ {x | c ^ q_n ≤ g x ^ q_n} := by
      intro x hx
      dsimp [S] at hx ⊢
      exact Real.rpow_le_rpow hc_pos.le hx hq_n_nonneg
    have hmain :
        c ^ q_n * μ.real S ≤ K ^ q_n := by
      have hmono :
          μ.real S ≤ μ.real {x | c ^ q_n ≤ g x ^ q_n} := by
        exact measureReal_mono hsubset (measure_ne_top μ _)
      calc
        c ^ q_n * μ.real S ≤ c ^ q_n * μ.real {x | c ^ q_n ≤ g x ^ q_n} := by
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ ∫ x, g x ^ q_n ∂μ := hmarkov
        _ ≤ K ^ q_n := by
          let Ihalf : ℝ := ∫ x, g x ^ q_n ∂μ
          let Ibig : ℝ := superIterIntegralInv (d := d) (u := u) p₀ n
          have hIhalf_nonneg : 0 ≤ Ihalf := by
            dsimp [Ihalf]
            refine integral_nonneg ?_
            intro x
            exact Real.rpow_nonneg (hg_nonneg x) _
          have hIbig_nonneg : 0 ≤ Ibig := by
            dsimp [Ibig, superIterIntegralInv]
            refine integral_nonneg ?_
            intro x
            positivity
          have hIhalf_eq :
              Ihalf = ∫ x in Bhalf, f x ^ p_n ∂volume := by
            dsimp [Ihalf, μ, Bhalf]
            congr with x
            exact hgq_eq x
          have hIhalf_le_big : Ihalf ≤ Ibig := by
            calc
              Ihalf = ∫ x in Bhalf, f x ^ p_n ∂volume := hIhalf_eq
              _ ≤ ∫ x in Metric.ball (0 : E) (moserRadius n), f x ^ p_n ∂volume := by
                  exact setIntegral_mono_set ((hiter n).1) (ae_of_all _ (by intro x; positivity))
                    (ae_of_all _ hBsub)
              _ = Ibig := by rfl
          have hroot_half_le :
              Ihalf ^ (1 / q_n) ≤ K := by
            have hroot_big_le :
                Ibig ^ (1 / q_n) ≤ K := by
              have hq_inv :
                  1 / q_n = (1 / p_n) * (p₀ / 2) := by
                dsimp [q_n, p_n, moserExponentSeq]
                field_simp [hp₀.ne', pow_ne_zero n (moserChi_pos (d := d) hd).ne']
              have hpow_le :
                  superIterNormInv (d := d) (u := u) p₀ n ^ (p₀ / 2) ≤
                    (((C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
                      (1 / p₀)) *
                      superIterNormInv (d := d) (u := u) p₀ 0) ^ (p₀ / 2) := by
                exact Real.rpow_le_rpow
                  (by
                    dsimp [superIterNormInv]
                    exact Real.rpow_nonneg hIbig_nonneg _)
                  ((hiter n).2)
                  (by positivity)
              calc
                Ibig ^ (1 / q_n)
                    = superIterNormInv (d := d) (u := u) p₀ n ^ (p₀ / 2) := by
                        dsimp [Ibig, superIterNormInv]
                        rw [hq_inv, ← Real.rpow_mul hIbig_nonneg]
                _ ≤ (((C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
                      (1 / p₀)) *
                      superIterNormInv (d := d) (u := u) p₀ 0) ^ (p₀ / 2) := hpow_le
                _ = K := by
                      dsimp [K]
                      simpa using supersolutionInvMajorant_rpow_half
                        (d := d) A (u := u) hp₀
            calc
              Ihalf ^ (1 / q_n) ≤ Ibig ^ (1 / q_n) := by
                exact Real.rpow_le_rpow hIhalf_nonneg hIhalf_le_big (by positivity)
              _ ≤ K := hroot_big_le
          have hIhalf_le_K : Ihalf ≤ K ^ q_n := by
            have hIhalf_pow :
                (Ihalf ^ (1 / q_n)) ^ q_n = Ihalf := by
              calc
                (Ihalf ^ (1 / q_n)) ^ q_n = Ihalf ^ ((1 / q_n) * q_n) := by
                  rw [← Real.rpow_mul hIhalf_nonneg]
                _ = Ihalf ^ (1 : ℝ) := by
                  congr 2
                  field_simp [hq_n_pos.ne']
                _ = Ihalf := by rw [Real.rpow_one]
            calc
              Ihalf = (Ihalf ^ (1 / q_n)) ^ q_n := hIhalf_pow.symm
              _ ≤ K ^ q_n := by
                exact Real.rpow_le_rpow
                  (Real.rpow_nonneg hIhalf_nonneg _)
                  hroot_half_le hq_n_nonneg
          exact hIhalf_le_K
    have hcq_pos : 0 < c ^ q_n := by
      exact Real.rpow_pos_of_pos hc_pos q_n
    have hdiv :
        μ.real S ≤ K ^ q_n / c ^ q_n := by
      rw [le_div_iff₀ hcq_pos]
      simpa [mul_comm] using hmain
    simpa [q_n, p_n] using (show μ.real S ≤ (K / c) ^ q_n by
      rwa [← Real.div_rpow hK_nonneg hc_pos.le q_n] at hdiv)
  have hS_nonneg : 0 ≤ μ.real S := measureReal_nonneg
  by_contra hS_ne
  have hS_pos : 0 < μ.real S := lt_of_le_of_ne hS_nonneg (Ne.symm hS_ne)
  rw [Metric.tendsto_atTop] at hratio_tendsto
  obtain ⟨N, hN⟩ := hratio_tendsto (μ.real S / 2) (by linarith)
  have hYN_nonneg : 0 ≤ (K / c) ^ (2 * moserChi d ^ N) := by
    exact hS_nonneg.trans (hmeasure_le N)
  have hYN_lt : (K / c) ^ (2 * moserChi d ^ N) < μ.real S / 2 := by
    have hdist := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hYN_nonneg] at hdist
  linarith [hmeasure_le N]
end DeGiorgi
