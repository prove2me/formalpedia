-- Prove2me | solution 1 for BddSupp.tendstoLocallyUniformly_gradPotReg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:46.141886+00:00
-- url     : https://prove2.me/submissions/9a37f1b4-dcbc-45c9-998d-cb3b668deba3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_8b.hex_d3.Thm_integrableOn_ball_inv_norm
public import Theorems.hex_58.hex_72.Thm_BddSupp_nonneg_M
public import Theorems.hex_d5.hex_17.Thm_continuous_gradReg
public import Theorems.hex_64.hex_19.Thm_measurable_gradKer
public import Theorems.hex_43.hex_a9.Thm_norm_gradReg_sub_gradKer_le
public import Theorems.hex_ca.hex_fd.Thm_tendsto_gradReg
public import Theorems.hex_11.hex_b8.Thm_BddSupp_norm_gradPotReg_sub_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) :
    TendstoLocallyUniformly (fun n : ℕ => gradPotReg (1 / (n + 1 : ℝ)) f) (gradPot f) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set R' := R + ρ + 1
  -- the integrals of the kernel differences tend to zero
  have hI : Tendsto (fun n : ℕ => ∫ y in ball (0 : ℂ) R',
      ‖gradReg (1 / (n + 1 : ℝ)) y - gradKer y‖) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball (0 : ℂ) R'))
      (F := fun (n : ℕ) y => ‖gradReg (1 / (n + 1 : ℝ)) y - gradKer y‖) (f := fun _ => (0 : ℝ))
      (fun y => ‖y‖⁻¹) (fun n => ?_) (integrableOn_ball_inv_norm R') (fun n => ?_) ?_
    · simpa using this
    · exact (((continuous_gradReg (by positivity)).measurable.sub
        measurable_gradKer).norm).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        simpa using norm_gradReg_sub_gradKer_le (ε := 1 / (n + 1 : ℝ)) y
    · refine Eventually.of_forall fun y => ?_
      have := (tendsto_gradReg y).sub_const (gradKer y)
      simpa using this.norm
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hM := hf.nonneg_M
  have hev : ∀ᶠ n : ℕ in atTop, M * ∫ y in ball (0 : ℂ) R',
      ‖gradReg (1 / (n + 1 : ℝ)) y - gradKer y‖ < δ := by
    have := (hI.const_mul M)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with n hn w hw
  rw [dist_eq_norm, norm_sub_rev]
  have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 (hR hw)
  exact (hf.norm_gradPotReg_sub_le (by positivity) hwR).trans_lt hn
end BddSupp
