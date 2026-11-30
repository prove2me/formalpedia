-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_proof_e5a8eeb77f1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:07.725064+00:00
-- url     : https://prove2.me/submissions/e08efe6c-1bf9-4a77-bd68-4b521557d74c

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_9a.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexTaylor
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound
import Theorems.hex_a8.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_exists_diag_d2c52f4bac18
import Theorems.hex_12.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_exists_mulVec_bound_6f9bddff0238
import Theorems.hex_99.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_mulVec_5fe14bebffa7
import Theorems.hex_47.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_analyticAt_poly_855e645aee0e
import Theorems.hex_fb.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_measurePreserving_mulVec_949cd03d64a4
import Theorems.hex_b5.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_gaussDiscMass_pos_a4e4a45e6a81
import Theorems.hex_9a.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_tendsto_inv_gaussDiscMass_dc2cac73da81
import Theorems.hex_d7.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_det_smul_re_344f7eb9f561
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_43.hex_88.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_isOpen_iff_3d007405dc62
import Theorems.hex_df.hex_55.Thm_ReciprocityTheory_AnForm_M_hessC_posSemidef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Asymptotics ReciprocityTheory.AnForm Matrix
open scoped ComplexOrder
noncomputable section
open ChartBergmanBound
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ChartBergmanBound
theorem _root_.solution (hP : PolydiscSubmean.Statement) (hT : ComplexTaylorTwo.Statement) :
    ChartBergmanBound.Statement := by
  intro D U ψ ρ y₀ hU hy₀ hψ hρ hρ0 hlevi ε hε
  have hψ' : ContDiffAt ℝ 2 ψ y₀ := hψ.contDiffAt (hU.mem_nhds hy₀)
  have hH : (hessC ψ y₀).PosSemidef := ReciprocityTheory.AnForm.M.hessC_posSemidef ψ y₀ hψ' hlevi
  obtain ⟨N, lam, hNdet, hNinj, hlam, hdet, hq⟩ := exists_diag hH
  obtain ⟨a, b, hr⟩ := hT D ψ y₀ hψ'
  rw [det_smul_re hdet]
  set Λ : ℝ := ∏ j, lam j / Real.pi with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.prod_nonneg fun j _ => div_nonneg (hlam j) Real.pi_pos.le
  obtain ⟨C, hC0, hC⟩ := exists_mulVec_bound N
  set ρ₀ := ρ y₀ with hρ₀
  have hΛε : Λ < Λ + ε * ρ₀ := lt_add_of_pos_right _ (mul_pos hε hρ0)
  have hlim : Tendsto (fun R => ∏ j, 1 / gaussDiscMass (lam j) R) atTop (𝓝 Λ) :=
    tendsto_finsetProd _ fun j _ => tendsto_inv_gaussDiscMass (hlam j)
  obtain ⟨R, hRlt, hR1⟩ :=
    ((hlim.eventually_mem (Iio_mem_nhds hΛε)).and (eventually_ge_atTop (1 : ℝ))).exists
  have hR0 : 0 < R := by linarith
  set g : ℝ := ∏ j, 1 / gaussDiscMass (lam j) R with hg
  have hIpos : 0 < ∏ j, gaussDiscMass (lam j) R :=
    Finset.prod_pos fun j _ => gaussDiscMass_pos (hlam j) hR0
  have hgI : g * ∏ j, gaussDiscMass (lam j) R = 1 := by
    rw [hg, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => one_div_mul_cancel (gaussDiscMass_pos (hlam j) hR0).ne'
  set K : ℝ := C ^ 2 * R ^ 2 with hK
  have hcont : ContinuousAt (fun t : ℝ => Real.exp (t * K) / (1 - t) * g) 0 :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)).mul continuousAt_const
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (t * K) / (1 - t) * g < Λ + ε * ρ₀ :=
    hcont.eventually_mem (Iio_mem_nhds (by simpa using hRlt))
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Real.exp (t * K) / (1 - t) * g < Λ + ε * ρ₀ ∧ t < 1) ∧
      0 < t :=
    ((hev.and (Iio_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ⟨htlt, ht1⟩, ht0⟩ := hev'.exists
  have h1t : 0 < 1 - t := by linarith
  have hρev : ∀ᶠ y in 𝓝 y₀, (1 - t) * ρ₀ < ρ y :=
    (hρ.continuousAt (hU.mem_nhds hy₀)).eventually_mem (Ioi_mem_nhds (by nlinarith))
  obtain ⟨δ₁, hδ₁, hδr⟩ := Metric.eventually_nhds_iff.1 (hr.def ht0)
  obtain ⟨δ₂, hδ₂, hδρ⟩ := Metric.eventually_nhds_iff.1 hρev
  obtain ⟨δ₃, hδ₃, hδU⟩ := Metric.isOpen_iff.1 hU y₀ hy₀
  set δ := min δ₁ (min δ₂ δ₃) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((C * R / δ) ^ 2)
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn F hF
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnbig : (C * R / δ) ^ 2 < n := hn₀.trans_le (by exact_mod_cast le_of_max_le_left hn)
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  set s := R / Real.sqrt n with hs
  have hCs : C * s < δ := by
    have h1 : C * R / δ < Real.sqrt n := Real.lt_sqrt_of_sq_lt hnbig
    rw [div_lt_iff₀ hδ0] at h1
    rw [hs, ← mul_div_assoc, div_lt_iff₀ hsqrt]
    linarith
  have hs2 : (n : ℝ) * s ^ 2 = R ^ 2 := by
    rw [hs, div_pow, Real.sq_sqrt hnpos.le]
    field_simp
  set B := Metric.closedBall (0 : Fin D → ℂ) s with hB
  have hzB : ∀ w ∈ B, ‖N *ᵥ w‖ < δ ∧ (n : ℝ) * ‖N *ᵥ w‖ ^ 2 ≤ K := by
    intro w hw
    have hw' : ‖w‖ ≤ s := by simpa [hB] using hw
    have h1 : ‖N *ᵥ w‖ ≤ C * s := (hC w).trans (by gcongr)
    refine ⟨h1.trans_lt hCs, ?_⟩
    calc (n : ℝ) * ‖N *ᵥ w‖ ^ 2 ≤ n * (C * s) ^ 2 := by gcongr
      _ = C ^ 2 * (n * s ^ 2) := by ring
      _ = K := by rw [hs2]
  have hΦU : ∀ w ∈ B, y₀ + N *ᵥ w ∈ U := fun w hw => hδU (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hzB w hw).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  set G : (Fin D → ℂ) → ℂ := fun w => F (y₀ + N *ᵥ w) *
    Complex.exp (((-(n : ℝ) / 2 : ℝ) : ℂ) * (a ⬝ᵥ (N *ᵥ w) + (N *ᵥ w) ⬝ᵥ (b *ᵥ (N *ᵥ w))))
    with hGdef
  have hG0 : G 0 = F y₀ := by simp [hGdef]
  have hGan : AnalyticOnNhd ℂ G B := by
    intro w hw
    have hlin := analyticAt_mulVec N w
    have haff : AnalyticAt ℂ (fun w : Fin D → ℂ => y₀ + N *ᵥ w) w := analyticAt_const.add hlin
    have hPa : AnalyticAt ℂ
        (fun w : Fin D → ℂ => a ⬝ᵥ (N *ᵥ w) + (N *ᵥ w) ⬝ᵥ (b *ᵥ (N *ᵥ w))) w :=
      (analyticAt_poly a b (N *ᵥ w)).comp hlin
    exact ((hF _ (hΦU w hw)).comp_of_eq haff rfl).mul ((analyticAt_const.mul hPa).cexp)
  have hPn := hP D n lam R G (by omega) hR0 hlam hGan
  rw [hG0] at hPn
  set k : ℝ := (1 - t) * ρ₀ * Real.exp (-(n : ℝ) * ψ y₀) * Real.exp (-(t * K)) with hk
  have hk0 : 0 ≤ k := by positivity

  have hpt : ∀ w ∈ B, ENNReal.ofReal (k * (‖G w‖ ^ 2 *
        Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2))) ≤
      ENNReal.ofReal (‖F (y₀ + N *ᵥ w)‖ ^ 2 * Real.exp (-(n : ℝ) * ψ (y₀ + N *ᵥ w)) *
        ρ (y₀ + N *ᵥ w)) := by
    intro w hw
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hzδ, hzK⟩ := hzB w hw
    have hqw := hq w
    have hGw : ‖G w‖ ^ 2 = ‖F (y₀ + N *ᵥ w)‖ ^ 2 *
        Real.exp (-(n : ℝ) * (a ⬝ᵥ (N *ᵥ w) + (N *ᵥ w) ⬝ᵥ (b *ᵥ (N *ᵥ w))).re) := by
      simp only [hGdef]
      rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, mul_pow, sq (Real.exp _),
        ← Real.exp_add]
      congr 2
      ring
    set z := N *ᵥ w with hz
    have hzδ₁ : dist z 0 < δ₁ := by
      rw [dist_zero_right]; exact hzδ.trans_le (min_le_left _ _)
    have hzδ₂ : dist (y₀ + z) y₀ < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hzδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hrem := hδr hzδ₁
    have hρy := hδρ hzδ₂
    simp only [norm_pow, Real.norm_eq_abs, abs_norm] at hrem
    set r := ψ (y₀ + z) - ψ y₀ - (a ⬝ᵥ z + z ⬝ᵥ (b *ᵥ z)).re -
      (z ⬝ᵥ (hessC ψ y₀ *ᵥ star z)).re with hrdef
    have hr1 : r ≤ t * ‖z‖ ^ 2 := (le_abs_self _).trans hrem
    have hexp : Real.exp (-(n : ℝ) * ψ (y₀ + z)) =
        Real.exp (-(n : ℝ) * (a ⬝ᵥ z + z ⬝ᵥ (b *ᵥ z)).re) * Real.exp (-(n : ℝ) * ψ y₀) *
          Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2) * Real.exp (-(n : ℝ) * r) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hqw, hrdef]
      congr 1
      ring
    have hnr : -(t * K) ≤ -(n : ℝ) * r := by
      have : (n : ℝ) * r ≤ t * K := by
        calc (n : ℝ) * r ≤ n * (t * ‖z‖ ^ 2) := by gcongr
          _ = t * (n * ‖z‖ ^ 2) := by ring
          _ ≤ t * K := by gcongr
      linarith
    rw [hexp, hGw, hk]
    set X := ‖F (y₀ + z)‖ ^ 2 * Real.exp (-(n : ℝ) * (a ⬝ᵥ z + z ⬝ᵥ (b *ᵥ z)).re) *
      Real.exp (-(n : ℝ) * ψ y₀) * Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2) with hX
    have hX0 : 0 ≤ X := by positivity
    calc (1 - t) * ρ₀ * Real.exp (-(n : ℝ) * ψ y₀) * Real.exp (-(t * K)) *
          (‖F (y₀ + z)‖ ^ 2 * Real.exp (-(n : ℝ) * (a ⬝ᵥ z + z ⬝ᵥ (b *ᵥ z)).re) *
            Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2))
        = X * (Real.exp (-(t * K)) * ((1 - t) * ρ₀)) := by rw [hX]; ring
      _ ≤ X * (Real.exp (-(n : ℝ) * r) * ρ (y₀ + z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 hnr) hρy.le
            (by positivity) (Real.exp_pos _).le) hX0
      _ = ‖F (y₀ + z)‖ ^ 2 * (Real.exp (-(n : ℝ) * (a ⬝ᵥ z + z ⬝ᵥ (b *ᵥ z)).re) *
            Real.exp (-(n : ℝ) * ψ y₀) * Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2) *
            Real.exp (-(n : ℝ) * r)) * ρ (y₀ + z) := by rw [hX]; ring

  have hΦ : MeasurePreserving (fun w : Fin D → ℂ => y₀ + N *ᵥ w) volume volume :=
    (measurePreserving_add_left volume y₀).comp (measurePreserving_mulVec hNdet)
  have hemb : MeasurableEmbedding (fun w : Fin D → ℂ => y₀ + N *ᵥ w) := by
    have hker : LinearMap.ker (Matrix.toLin' N) = ⊥ := LinearMap.ker_eq_bot.2 hNinj
    exact ((Homeomorph.addLeft y₀).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective hker)).measurableEmbedding
  have hint : ENNReal.ofReal (∫ w in B, ‖G w‖ ^ 2 *
        Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2)) ≤
      ∫⁻ w in B, ENNReal.ofReal (‖G w‖ ^ 2 * Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2)) := by
    calc _ ≤ ‖∫ w in B, ‖G w‖ ^ 2 * Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2)‖ₑ := by
          rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ∫⁻ w in B, ‖‖G w‖ ^ 2 * Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2)‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = _ := lintegral_congr fun w => Real.enorm_eq_ofReal (by positivity)
  have hmain : ENNReal.ofReal (k * (‖F y₀‖ ^ 2 * ((n : ℝ) ^ D)⁻¹ *
        ∏ j, gaussDiscMass (lam j) R)) ≤
      ∫⁻ y in U, ENNReal.ofReal (‖F y‖ ^ 2 * Real.exp (-(n : ℝ) * ψ y) * ρ y) := by
    calc _ ≤ ENNReal.ofReal (k * ∫ w in B, ‖G w‖ ^ 2 *
            Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPn hk0)
      _ = ENNReal.ofReal k * ENNReal.ofReal (∫ w in B, ‖G w‖ ^ 2 *
            Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2)) := ENNReal.ofReal_mul hk0
      _ ≤ ENNReal.ofReal k * ∫⁻ w in B, ENNReal.ofReal (‖G w‖ ^ 2 *
            Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2)) := by gcongr
      _ = ∫⁻ w in B, ENNReal.ofReal k * ENNReal.ofReal (‖G w‖ ^ 2 *
            Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2)) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ w in B, ENNReal.ofReal (k * (‖G w‖ ^ 2 *
            Real.exp (-(n : ℝ) * ∑ j, lam j * ‖w j‖ ^ 2))) :=
          lintegral_congr fun w => (ENNReal.ofReal_mul hk0).symm
      _ ≤ ∫⁻ w in B, ENNReal.ofReal (‖F (y₀ + N *ᵥ w)‖ ^ 2 *
            Real.exp (-(n : ℝ) * ψ (y₀ + N *ᵥ w)) * ρ (y₀ + N *ᵥ w)) :=
          setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hpt
      _ = ∫⁻ y in (fun w : Fin D → ℂ => y₀ + N *ᵥ w) '' B,
            ENNReal.ofReal (‖F y‖ ^ 2 * Real.exp (-(n : ℝ) * ψ y) * ρ y) :=
          hΦ.setLIntegral_comp_emb hemb
            (fun y => ENNReal.ofReal (‖F y‖ ^ 2 * Real.exp (-(n : ℝ) * ψ y) * ρ y)) B
      _ ≤ _ := lintegral_mono_set (image_subset_iff.2 hΦU)

  have hkey : 1 ≤ (Λ / ρ₀ + ε) *
      ((1 - t) * ρ₀ * Real.exp (-(t * K)) * ∏ j, gaussDiscMass (lam j) R) := by
    have e1 : Real.exp (t * K) * g < (Λ + ε * ρ₀) * (1 - t) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1t] at htlt
      exact htlt
    have e2 : Real.exp (t * K) < (Λ + ε * ρ₀) * (1 - t) * ∏ j, gaussDiscMass (lam j) R := by
      have := mul_lt_mul_of_pos_right e1 hIpos
      rwa [mul_assoc, hgI, mul_one] at this
    have e3 : (Λ / ρ₀ + ε) * ρ₀ = Λ + ε * ρ₀ := by field_simp
    have e4 : Real.exp (t * K) * Real.exp (-(t * K)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (t * K) * Real.exp (-(t * K)) := e4.symm
      _ ≤ ((Λ + ε * ρ₀) * (1 - t) * ∏ j, gaussDiscMass (lam j) R) * Real.exp (-(t * K)) :=
          mul_le_mul_of_nonneg_right e2.le (Real.exp_pos _).le
      _ = (Λ / ρ₀ + ε) * ((1 - t) * ρ₀ * Real.exp (-(t * K)) * ∏ j, gaussDiscMass (lam j) R) := by
          rw [← e3]; ring
  have hKc : 0 ≤ (Λ / ρ₀ + ε) * (n : ℝ) ^ D :=
    mul_nonneg (add_nonneg (div_nonneg hΛ0 hρ0.le) hε.le) (by positivity)
  calc ENNReal.ofReal (‖F y₀‖ ^ 2 * Real.exp (-(n : ℝ) * ψ y₀))
      ≤ ENNReal.ofReal ((Λ / ρ₀ + ε) * (n : ℝ) ^ D) *
          ENNReal.ofReal (k * (‖F y₀‖ ^ 2 * ((n : ℝ) ^ D)⁻¹ * ∏ j, gaussDiscMass (lam j) R)) := by
        rw [← ENNReal.ofReal_mul hKc]
        apply ENNReal.ofReal_le_ofReal
        have hnD : (n : ℝ) ^ D * ((n : ℝ) ^ D)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        calc ‖F y₀‖ ^ 2 * Real.exp (-(n : ℝ) * ψ y₀)
            = ‖F y₀‖ ^ 2 * Real.exp (-(n : ℝ) * ψ y₀) * 1 := (mul_one _).symm
          _ ≤ ‖F y₀‖ ^ 2 * Real.exp (-(n : ℝ) * ψ y₀) * ((Λ / ρ₀ + ε) *
              ((1 - t) * ρ₀ * Real.exp (-(t * K)) * ∏ j, gaussDiscMass (lam j) R)) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
          _ = (Λ / ρ₀ + ε) * (n : ℝ) ^ D *
              (k * (‖F y₀‖ ^ 2 * ((n : ℝ) ^ D)⁻¹ * ∏ j, gaussDiscMass (lam j) R)) := by
            rw [hk]
            linear_combination (-(‖F y₀‖ ^ 2 * Real.exp (-(n : ℝ) * ψ y₀) * ((Λ / ρ₀ + ε) *
              ((1 - t) * ρ₀ * Real.exp (-(t * K)) * ∏ j, gaussDiscMass (lam j) R)))) * hnD
    _ ≤ _ := by gcongr
end ChartBergmanBound
end GroundTheory.Heights₂.Heights.HilbertSamuel
