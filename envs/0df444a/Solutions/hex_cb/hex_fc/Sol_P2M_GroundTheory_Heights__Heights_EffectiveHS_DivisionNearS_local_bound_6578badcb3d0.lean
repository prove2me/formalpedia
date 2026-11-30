-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_local_bound_6578badcb3d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:17:50.285202+00:00
-- url     : https://prove2.me/submissions/0fda587b-9a5b-4278-923d-cf186ab42c11

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity
import Theorems.hex_7a.hex_96.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_esum_pos_3b3b4f782b6d
import Theorems.hex_24.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_bound_of_iteratedFDeriv_eq_zero_af186c00be85
import Theorems.hex_86.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_lowerBound_of_det_ne_zero_bda15163d9ca
import Theorems.hex_87.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_mem_source_chartIdx_b8ae685a8174
import Theorems.hex_d1.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_s_mem_6ece6c021084
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution (X : EmbDatum D) (Z : ZeroDatum X) (φA : TwistWeight X.A X.L₂ X.L D)
    (T : ℕ) (hDT : D ≤ T) (F : Fin X.A.n → X.U → ℂ) (hF : F ∈ topSections X.A X.L₂ X.L (D + T))
    (hfil : IsFil X.A Z.s F (T - D)) (t : ℝ) (ht : 0 < t + 1) (x₀ : X.U)
    (hx₀ : x₀ ∈ zeroSet X.A Z.s) (c : Fin X.A.n) (hc : c = chartIdx X.A x₀) :
    ∃ ε > (0 : ℝ), ∃ K : ℝ, Metric.ball (X.A.chart c x₀) ε ⊆ (X.A.chart c).target ∧
      ∀ w ∈ Metric.ball (X.A.chart c x₀) ε,
        ENNReal.ofReal (2 ^ D * ‖F c ((X.A.chart c).symm w)‖ ^ 2 *
            (∑ i, ‖Z.s i c ((X.A.chart c).symm w)‖ ^ 2) ^ (-(t + 1)) *
            Real.exp (-(φA.φ c ((X.A.chart c).symm w) +
              ((T : ℝ) - 1 - t) * fsWeight X.e c ((X.A.chart c).symm w)))) ≤
          ENNReal.ofReal (K * ‖w - X.A.chart c x₀‖ ^ (2 * ((T : ℝ) - D) - 2 * (t + 1))) := by
  subst hc
  set c := chartIdx X.A x₀
  set w₀ := X.A.chart c x₀
  have hx₀s : x₀ ∈ (X.A.chart c).source := mem_source_chartIdx X.A x₀
  have hw₀t : w₀ ∈ (X.A.chart c).target := (X.A.chart c).map_source hx₀s
  have hsymm : (X.A.chart c).symm w₀ = x₀ := (X.A.chart c).left_inv hx₀s
  have hmem : w₀ ∈ (X.A.chart c).target ∩ (X.A.chart c).symm ⁻¹' (X.A.chart c).source :=
    ⟨hw₀t, by simpa [hsymm] using hx₀s⟩
  have hnhd : (X.A.chart c).target ∩ (X.A.chart c).symm ⁻¹' (X.A.chart c).source ∈ 𝓝 w₀ :=
    ((X.A.chart c).continuousOn_symm.isOpen_inter_preimage (X.A.chart c).open_target
      (X.A.chart c).open_source).mem_nhds hmem

  have hfan : AnalyticAt ℂ (F c ∘ (X.A.chart c).symm) w₀ := hF.1 c c w₀ hmem
  obtain ⟨C₁, hC₁⟩ := exists_bound_of_iteratedFDeriv_eq_zero hfan (T - D)
    (fun k hk => hfil x₀ hx₀ k hk)

  set σ : (Fin D → ℂ) → (Fin D → ℂ) := fun z i => Z.s i c ((X.A.chart c).symm z)
  have hσd : DifferentiableAt ℂ σ w₀ :=
    differentiableAt_pi.mpr fun i => ((s_mem X Z i).1 c c w₀ hmem).differentiableAt
  have hdet : LinearMap.det (fderiv ℂ σ w₀ : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ)) ≠ 0 :=
    Z.nondeg x₀ hx₀
  have hσ0 : σ w₀ = 0 := funext fun i => by simp only [σ, hsymm]; exact hx₀ i
  obtain ⟨κ, hκ, hκb⟩ := exists_lowerBound_of_det_ne_zero hσd.hasFDerivAt hdet hσ0

  set h : (Fin D → ℂ) → ℝ := fun w => Real.exp (-(φA.φ c ((X.A.chart c).symm w) +
    ((T : ℝ) - 1 - t) * fsWeight X.e c ((X.A.chart c).symm w)))
  have hφc : ContinuousAt (fun w => φA.φ c ((X.A.chart c).symm w)) w₀ :=
    ((φA.smooth c c).continuousOn).continuousAt hnhd
  have hEc : ContinuousAt (fun w => ∑ k, ‖X.e k c ((X.A.chart c).symm w)‖ ^ 2) w₀ := by
    have hk : ∀ k, ContinuousAt (fun w => X.e k c ((X.A.chart c).symm w)) w₀ := fun k =>
      ((X.e_mem k).1 c c w₀ hmem).continuousAt
    exact tendsto_finsetSum Finset.univ fun k _ => (hk k).norm.pow 2
  have hE0 : (∑ k, ‖X.e k c ((X.A.chart c).symm w₀)‖ ^ 2) ≠ 0 := by
    rw [hsymm]; exact (esum_pos X c x₀ hx₀s).ne'
  have hcont : ContinuousAt h w₀ :=
    (hφc.add (continuousAt_const.mul (hEc.log hE0))).neg.rexp
  have hev : ∀ᶠ w in 𝓝 w₀, h w < h w₀ + 1 := hcont.eventually (gt_mem_nhds (lt_add_one _))
  have hall := (show ∀ᶠ w in 𝓝 w₀, w ∈ (X.A.chart c).target from
    (X.A.chart c).open_target.mem_nhds hw₀t).and (hC₁.and (hκb.and hev))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hh0 : 0 < h w₀ := Real.exp_pos _
  refine ⟨ε, hε, 2 ^ D * C₁ ^ 2 * (κ ^ 2) ^ (-(t + 1)) * (h w₀ + 1), fun w hw => (hball w hw).1,
    fun w hw => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := hball w hw
  apply ENNReal.ofReal_le_ofReal
  have hK : 0 ≤ 2 ^ D * C₁ ^ 2 * (κ ^ 2) ^ (-(t + 1)) * (h w₀ + 1) := by positivity
  by_cases hw0 : w = w₀
  · have hS0 : ∑ i, ‖Z.s i c ((X.A.chart c).symm w)‖ ^ 2 = 0 := by
      rw [hw0, hsymm]; simp [show ∀ i, Z.s i c x₀ = 0 from hx₀]
    rw [hS0, Real.zero_rpow (by linarith)]
    simp only [mul_zero, zero_mul]
    exact mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)
  · set r := ‖w - w₀‖ with hr
    have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hw0)
    set S := ∑ i, ‖Z.s i c ((X.A.chart c).symm w)‖ ^ 2
    have hσS : ‖σ w‖ ≤ Real.sqrt S := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun i => ‖Z.s i c ((X.A.chart c).symm w)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    have hS : κ ^ 2 * r ^ 2 ≤ S := by
      have : (κ * r) ^ 2 ≤ (Real.sqrt S) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (h2.trans hσS) 2
      rwa [Real.sq_sqrt (by positivity), mul_pow] at this
    have hSr : S ^ (-(t + 1)) ≤ (κ ^ 2 * r ^ 2) ^ (-(t + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hS (by linarith)
    have hF2 : ‖F c ((X.A.chart c).symm w)‖ ^ 2 ≤ (C₁ * r ^ (T - D)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hra : r ^ (2 * ((T : ℝ) - D) - 2 * (t + 1)) =
        (r ^ (T - D)) ^ 2 * (r ^ 2) ^ (-(t + 1)) := by
      rw [← pow_mul, ← Real.rpow_natCast r ((T - D) * 2), ← Real.rpow_two r,
        ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
      congr 1
      push_cast [Nat.cast_sub hDT]
      ring
    calc 2 ^ D * ‖F c ((X.A.chart c).symm w)‖ ^ 2 * S ^ (-(t + 1)) * h w
        ≤ 2 ^ D * (C₁ * r ^ (T - D)) ^ 2 * (κ ^ 2 * r ^ 2) ^ (-(t + 1)) * (h w₀ + 1) := by
          gcongr
      _ = 2 ^ D * C₁ ^ 2 * (κ ^ 2) ^ (-(t + 1)) * (h w₀ + 1) *
            r ^ (2 * ((T : ℝ) - D) - 2 * (t + 1)) := by
          rw [hra, Real.mul_rpow (by positivity) (by positivity)]; ring
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
