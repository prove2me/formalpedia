-- Prove2me | solution 1 for DeGiorgi.regularizedLog_halfBall_exp_average_to_origin_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:42:09.799243+00:00
-- url     : https://prove2.me/submissions/3d803441-ef23-42bd-8cda-c6361c7391b9

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_77.hex_2b.Thm_DeGiorgi_crossover_volumeReal_ball_eq
import Theorems.hex_30.hex_15.Thm_P2M_DeGiorgi_crossoverC__pos_c97431b9ff04
import Theorems.hex_68.hex_7b.Thm_DeGiorgi_regularizedLogMeasurable_measurable
import Theorems.hex_23.hex_f9.Thm_DeGiorgi_regularizedLog_smallBallAverage_to_origin_le
import Theorems.hex_88.hex_d2.Thm_DeGiorgi_regularizedLog_smallBall_exp_average_le
import Theorems.hex_d6.hex_26.Thm_DeGiorgi_C_JN_pos
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_6d.hex_7e.Thm_DeGiorgi_exists_finite_inner_ball_cover_with_card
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
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
set_option maxHeartbeats 800000
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) :
    let v := regularizedLogMeasurable (A := A) hu_pos hsuper hε
    let p := c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)
    let a := ⨍ z in Metric.ball (0 : E) (1 / 48 : ℝ), v z ∂volume
    let δ := 24 * (2 : ℝ) ^ (d + 1) *
      (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2))
    let Kloc := Real.exp (p * δ) * (1 + C_JN d)
    let Khalf := (Nat.ceil ((97 : ℝ) ^ d) : ℝ) * Kloc
    IntegrableOn (fun z => Real.exp (p * |v z - a|))
      (Metric.ball (0 : E) (1 / 2 : ℝ)) volume ∧
    (⨍ z in Metric.ball (0 : E) (1 / 2 : ℝ),
      Real.exp (p * |v z - a|) ∂volume) ≤ Khalf := by
  intro v p a δ Kloc Khalf
  let Bhalf : Set E := Metric.ball (0 : E) (1 / 2 : ℝ)
  let F : E → ℝ := fun z => Real.exp (p * |v z - a|)
  let μ : Measure E := volume.restrict Bhalf
  have hρ_pos : 0 < (1 / 48 : ℝ) := by norm_num
  have hhalf_pos : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨t, htcard, htmem, hcover, _⟩ :=
    exists_finite_inner_ball_cover_with_card
      (d := d) (x₀ := (0 : E))
      (r := (1 / 2 : ℝ)) (ρ := (1 / 48 : ℝ)) (R := 1)
      hhalf_pos hρ_pos (by norm_num)
  let G : E → ℝ := fun x => Finset.sum t (fun c => Set.indicator (Metric.ball c (1 / 48 : ℝ)) F x)
  have hΛsqrt_pos : 0 < A.1.Λ ^ ((1 : ℝ) / 2) := by
    have hΛge : 1 ≤ A.1.Λ := by
      have hΛ := A.1.hΛ
      rw [A.2] at hΛ
      simpa using hΛ
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hΛge) _
  have hp_pos : 0 < p := by
    exact div_pos (crossoverC'_pos (d := d)) hΛsqrt_pos
  have hp_nonneg : 0 ≤ p := hp_pos.le
  have hKloc_nonneg : 0 ≤ Kloc := by
    dsimp [Kloc]
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
    linarith [show 0 < C_JN d from C_JN_pos d]
  have hv_meas : Measurable v :=
    regularizedLogMeasurable_measurable (d := d) (A := A) hu_pos hsuper hε
  have hF_meas : Measurable F := by
    refine Real.measurable_exp.comp ?_
    exact measurable_const.mul ((hv_meas.sub measurable_const).abs)
  have hF_nonneg : ∀ z, 0 ≤ F z := by
    intro z
    exact le_of_lt (Real.exp_pos _)
  have hlocal_integrable :
      ∀ c ∈ t, IntegrableOn F (Metric.ball c (1 / 48 : ℝ)) volume := by
    intro c hc
    let ac : ℝ := ⨍ z in Metric.ball c (1 / 48 : ℝ), v z ∂volume
    let Fc : E → ℝ := fun z => Real.exp (p * |v z - ac|)
    have hcenter : c ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ) := htmem c hc
    have hbase :=
      regularizedLog_smallBall_exp_average_le (d := d) (A := A)
        hu_pos hsuper hε hcenter
    have hFc_int : IntegrableOn Fc (Metric.ball c (1 / 48 : ℝ)) volume := by
      simpa [v, p, Fc, ac] using hbase.1
    refine Integrable.mono' (hFc_int.const_mul (Real.exp (p * δ))) ?_ ?_
    · exact hF_meas.aestronglyMeasurable
    · filter_upwards with z
      have htri : |v z - a| ≤ |v z - ac| + |ac - a| := by
        simpa [ac, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (abs_sub_le (v z) ac a)
      have hchain :
          |ac - a| ≤ δ := by
        simpa [ac, a, δ] using
          (regularizedLog_smallBallAverage_to_origin_le (d := d) (A := A)
            hu_pos hsuper hε hcenter)
      have hbound : |v z - a| ≤ |v z - ac| + δ := by
        nlinarith [htri, hchain]
      have hmul : p * |v z - a| ≤ p * |v z - ac| + p * δ := by
        nlinarith
      have hmajor :
          F z ≤ Real.exp (p * δ) * Fc z := by
        calc
          F z = Real.exp (p * |v z - a|) := by rfl
          _ ≤ Real.exp (p * |v z - ac| + p * δ) := by
                exact Real.exp_le_exp.mpr hmul
          _ = Real.exp (p * δ) * Fc z := by
                rw [show p * |v z - ac| + p * δ = p * δ + p * |v z - ac| by ring,
                  Real.exp_add]
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg z)]
      exact hmajor
  have hlocal_integral_bound :
      ∀ c ∈ t,
        ∫ z in Metric.ball c (1 / 48 : ℝ), F z ∂volume ≤
          volume.real (Metric.ball c (1 / 48 : ℝ)) * Kloc := by
    intro c hc
    let ac : ℝ := ⨍ z in Metric.ball c (1 / 48 : ℝ), v z ∂volume
    let Fc : E → ℝ := fun z => Real.exp (p * |v z - ac|)
    have hcenter : c ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ) := htmem c hc
    have hbase :=
      regularizedLog_smallBall_exp_average_le (d := d) (A := A)
        hu_pos hsuper hε hcenter
    have hFc_int : IntegrableOn Fc (Metric.ball c (1 / 48 : ℝ)) volume := by
      simpa [v, p, Fc, ac] using hbase.1
    have hF_int : IntegrableOn F (Metric.ball c (1 / 48 : ℝ)) volume :=
      hlocal_integrable c hc
    have hpointwise :
        ∀ z ∈ Metric.ball c (1 / 48 : ℝ), F z ≤ Real.exp (p * δ) * Fc z := by
      intro z hz
      have htri : |v z - a| ≤ |v z - ac| + |ac - a| := by
        simpa [ac, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (abs_sub_le (v z) ac a)
      have hchain :
          |ac - a| ≤ δ := by
        simpa [ac, a, δ] using
          (regularizedLog_smallBallAverage_to_origin_le (d := d) (A := A)
            hu_pos hsuper hε hcenter)
      have hbound : |v z - a| ≤ |v z - ac| + δ := by
        nlinarith [htri, hchain]
      have hmul : p * |v z - a| ≤ p * |v z - ac| + p * δ := by
        nlinarith
      calc
        F z = Real.exp (p * |v z - a|) := by rfl
        _ ≤ Real.exp (p * |v z - ac| + p * δ) := by
              exact Real.exp_le_exp.mpr hmul
        _ = Real.exp (p * δ) * Fc z := by
              rw [show p * |v z - ac| + p * δ = p * δ + p * |v z - ac| by ring,
                Real.exp_add]
    have hmajor_int :
        ∫ z in Metric.ball c (1 / 48 : ℝ), F z ∂volume ≤
          ∫ z in Metric.ball c (1 / 48 : ℝ), Real.exp (p * δ) * Fc z ∂volume := by
      have hmajor_ae :
          ∀ᵐ z ∂(volume.restrict (Metric.ball c (1 / 48 : ℝ))),
            F z ≤ Real.exp (p * δ) * Fc z := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        exact hpointwise z hz
      have hmajor_int' :
          ∫ z, F z ∂(volume.restrict (Metric.ball c (1 / 48 : ℝ))) ≤
            ∫ z, Real.exp (p * δ) * Fc z ∂(volume.restrict (Metric.ball c (1 / 48 : ℝ))) := by
        exact integral_mono_ae hF_int (hFc_int.const_mul _) hmajor_ae
      simpa using hmajor_int'
    have hball_pos : 0 < volume.real (Metric.ball c (1 / 48 : ℝ)) := by
      exact ENNReal.toReal_pos
        (measure_ball_pos (μ := volume) c hρ_pos).ne'
        (measure_ball_lt_top (μ := volume) (x := c) (r := (1 / 48 : ℝ))).ne
    have hFc_avg :
        (⨍ z in Metric.ball c (1 / 48 : ℝ), Fc z ∂volume) ≤ 1 + C_JN d := by
      simpa [v, p, Fc, ac] using hbase.2
    have hFc_int_bound :
        ∫ z in Metric.ball c (1 / 48 : ℝ), Fc z ∂volume ≤
          volume.real (Metric.ball c (1 / 48 : ℝ)) * (1 + C_JN d) := by
      rw [MeasureTheory.setAverage_eq, smul_eq_mul] at hFc_avg
      rw [show (volume.real (Metric.ball c (1 / 48 : ℝ)))⁻¹ *
          ∫ z in Metric.ball c (1 / 48 : ℝ), Fc z ∂volume =
            (∫ z in Metric.ball c (1 / 48 : ℝ), Fc z ∂volume) /
              volume.real (Metric.ball c (1 / 48 : ℝ)) by
            field_simp [hball_pos.ne']] at hFc_avg
      simpa [mul_comm, mul_left_comm, mul_assoc] using (div_le_iff₀ hball_pos).mp hFc_avg
    calc
      ∫ z in Metric.ball c (1 / 48 : ℝ), F z ∂volume
          ≤ ∫ z in Metric.ball c (1 / 48 : ℝ), Real.exp (p * δ) * Fc z ∂volume := hmajor_int
      _ = Real.exp (p * δ) * ∫ z in Metric.ball c (1 / 48 : ℝ), Fc z ∂volume := by
            rw [integral_const_mul]
      _ ≤ Real.exp (p * δ) *
            (volume.real (Metric.ball c (1 / 48 : ℝ)) * (1 + C_JN d)) := by
              gcongr
      _ = volume.real (Metric.ball c (1 / 48 : ℝ)) * Kloc := by
            dsimp [Kloc]
            ring
  have hBcover :
      Bhalf ⊆ ⋃ c ∈ t, Metric.ball c (1 / 48 : ℝ) := by
    intro x hx
    exact hcover (Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hx)))
  have hterm_int :
      ∀ c ∈ t, Integrable (Set.indicator (Metric.ball c (1 / 48 : ℝ)) F) μ := by
    intro c hc
    exact ((hlocal_integrable c hc).integrable_indicator measurableSet_ball).mono_measure
      Measure.restrict_le_self
  have hsum_int :
      Integrable G μ := by
    dsimp [G]
    refine integrable_finset_sum _ ?_
    intro c hc
    exact hterm_int c hc
  have hdom_plain :
      ∀ᵐ x ∂μ, F x ≤ G x := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxcover := hBcover hx
    rw [Set.mem_iUnion] at hxcover
    obtain ⟨c, hxcover⟩ := hxcover
    rw [Set.mem_iUnion] at hxcover
    obtain ⟨hc, hxc⟩ := hxcover
    have hsum_nonneg :
        ∀ c' ∈ t, 0 ≤ Set.indicator (Metric.ball c' (1 / 48 : ℝ)) F x := by
      intro c' hc'
      by_cases hx' : x ∈ Metric.ball c' (1 / 48 : ℝ)
      · rw [Set.indicator_of_mem hx']
        exact hF_nonneg x
      · rw [Set.indicator_of_notMem hx']
    have hle :
        F x ≤ G x := by
      calc
        F x = Set.indicator (Metric.ball c (1 / 48 : ℝ)) F x := by
          symm
          exact (show Set.indicator (Metric.ball c (1 / 48 : ℝ)) F x = F x from
            Set.indicator_of_mem (f := F) hxc)
        _ ≤ G x := by
              exact Finset.single_le_sum hsum_nonneg (by simpa using hc)
    exact hle
  have hdom_ae :
      ∀ᵐ x ∂μ, ‖F x‖ ≤ G x := by
    filter_upwards [hdom_plain] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg x)]
    exact hx
  have hF_int_mu : Integrable F μ := by
    exact Integrable.mono' hsum_int hF_meas.aestronglyMeasurable hdom_ae
  have hint_le_sum :
      ∫ x, F x ∂μ ≤ ∫ x, G x ∂μ := by
    exact integral_mono_ae hF_int_mu hsum_int hdom_plain
  have hterm_le :
      ∀ c ∈ t,
        ∫ x, Set.indicator (Metric.ball c (1 / 48 : ℝ)) F x ∂μ ≤
          ∫ x in Metric.ball c (1 / 48 : ℝ), F x ∂volume := by
    intro c hc
    have hterm_nonneg :
        0 ≤ᵐ[volume] Set.indicator (Metric.ball c (1 / 48 : ℝ)) F := by
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.ball c (1 / 48 : ℝ)
        · rw [Set.indicator_of_mem hx]
          exact hF_nonneg x
        · rw [Set.indicator_of_notMem hx]
          positivity
    have hterm_int_vol :
        Integrable (Set.indicator (Metric.ball c (1 / 48 : ℝ)) F) volume :=
      (hlocal_integrable c hc).integrable_indicator measurableSet_ball
    calc
      ∫ x, Set.indicator (Metric.ball c (1 / 48 : ℝ)) F x ∂μ
          ≤ ∫ x, Set.indicator (Metric.ball c (1 / 48 : ℝ)) F x ∂volume := by
                exact integral_mono_measure Measure.restrict_le_self hterm_nonneg hterm_int_vol
      _ = ∫ x in Metric.ball c (1 / 48 : ℝ), F x ∂volume := by
            rw [integral_indicator measurableSet_ball]
  have hsmall_meas_le :
      ∀ c : E, volume.real (Metric.ball c (1 / 48 : ℝ)) ≤ volume.real Bhalf := by
    intro c
    rw [crossover_volumeReal_ball_eq (d := d) c hρ_pos]
    rw [crossover_volumeReal_ball_eq (d := d) (0 : E) hhalf_pos]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 48)
        (by norm_num : (1 / 48 : ℝ) ≤ 1 / 2) d)
      (by positivity)
  have hμ_eq : μ.real Set.univ = volume.real Bhalf := by
    simp [μ, Bhalf]
  have hμ_pos : 0 < μ.real Set.univ := by
    rw [hμ_eq]
    exact ENNReal.toReal_pos
      (measure_ball_pos (μ := volume) (0 : E) hhalf_pos).ne'
      (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := (1 / 2 : ℝ))).ne
  have hint_bound :
      ∫ x, F x ∂μ ≤ μ.real Set.univ * Khalf := by
    calc
      ∫ x, F x ∂μ
          ≤ ∫ x, G x ∂μ := hint_le_sum
      _ = Finset.sum t (fun c => ∫ x, Set.indicator (Metric.ball c (1 / 48 : ℝ)) F x ∂μ) := by
            dsimp [G]
            rw [integral_finset_sum]
            intro c hc
            exact hterm_int c hc
      _ ≤ Finset.sum t (fun c => ∫ x in Metric.ball c (1 / 48 : ℝ), F x ∂volume) := by
            refine Finset.sum_le_sum ?_
            intro c hc
            exact hterm_le c hc
      _ ≤ Finset.sum t (fun _ => volume.real Bhalf * Kloc) := by
            refine Finset.sum_le_sum ?_
            intro c hc
            exact le_trans (hlocal_integral_bound c hc) (by
              exact mul_le_mul_of_nonneg_right (hsmall_meas_le c) hKloc_nonneg)
      _ = (t.card : ℝ) * (volume.real Bhalf * Kloc) := by simp
      _ ≤ (Nat.ceil ((97 : ℝ) ^ d) : ℝ) * (volume.real Bhalf * Kloc) := by
            gcongr
            have h97 :
                (4 * (2 : ℝ)⁻¹ * 48 + 1 : ℝ) = 97 := by
              norm_num
            simpa [div_eq_mul_inv, h97] using htcard
      _ = μ.real Set.univ * Khalf := by
            rw [hμ_eq]
            dsimp [Khalf]
            ring
  have hAvg :
      (⨍ z in Bhalf, F z ∂volume) ≤ Khalf := by
    rw [MeasureTheory.setAverage_eq, smul_eq_mul]
    rw [show (volume.real Bhalf)⁻¹ * ∫ z in Bhalf, F z ∂volume =
        (μ.real Set.univ)⁻¹ * ∫ z, F z ∂μ by
          simp [μ, Bhalf]]
    rw [show (μ.real Set.univ)⁻¹ * ∫ z, F z ∂μ =
        (∫ z, F z ∂μ) / μ.real Set.univ by
          field_simp [hμ_pos.ne']]
    exact (div_le_iff₀ hμ_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hint_bound)
  exact ⟨by simpa [IntegrableOn, μ, Bhalf] using hF_int_mu, by simpa [Bhalf, F] using hAvg⟩
end DeGiorgi
