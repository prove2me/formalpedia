-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.convergence_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:37:23.827171+00:00
-- url     : https://prove2.me/submissions/ed895420-86cf-47eb-99c5-9f7f0584dfb5

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_bb.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyRegularizationBoundStatement
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Theorems.hex_f3.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_mass_approx
import Theorems.hex_55.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_core
import Theorems.hex_d0.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailBound_holds
import Theorems.hex_ca.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tail_uniform
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_T_mixed_energy_regularization_bound
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ConvergenceStatement := by
  intro e X _ _ _ _ _ A Θ L s n m W hΘ hpos hL hS hSNC hnorm th ph phT C₅ C t₀ hW hR hC2 g gT C₆
    hgc hgb hgl
  intro μT μ
  obtain ⟨hfin, -⟩ := GlobalTheory.T.mixed_energy_regularization_bound tailBound_holds A Θ L s m W hΘ hpos hL hS hSNC hnorm
    th ph phT C₅ C t₀ hW hR hC2
  obtain ⟨hg1, hg2, hg3⟩ := conv_core A Θ L s m W hΘ hpos hL hS hSNC hnorm th ph phT C₅ C t₀
    hW hR hC2 g gT C₆ hgc hgb hgl
  refine ⟨hfin, ?_, hg1, hg2, hg3⟩
  have hlog1 : ∀ y, 1 ≤ Real.log (rW L s y) := fun y => by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (rW_ge L s hnorm y)
  have hconst : TendstoLocallyUniformlyOn (fun (_ : ℝ) (_ : X) => (1 : ℝ)) (fun _ => 1)
      (𝓝[>] 0) (bdry s)ᶜ := by
    intro u hu x _
    exact ⟨Set.univ, Filter.univ_mem, Eventually.of_forall fun _ y _ => refl_mem_uniformity hu⟩
  have hc1 := (conv_core A Θ L s m W hΘ hpos hL hS hSNC hnorm th ph phT C₅ C t₀ hW hR hC2
    (fun _ => 1) (fun _ _ => 1) 1 (fun _ => continuousOn_const)
    (fun t y _ => by simpa using hlog1 y) hconst).2.2
  obtain ⟨K₂, t₁, ht₁, ht₁₀, hU⟩ := tail_uniform tailBound_holds A Θ L s m W hΘ hpos hL hS hSNC
    hnorm th ph phT C₅ C t₀ hW hR
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), mInt A (fun i => th i + Θ) (fun _ => 1) =
      ∫ y, (fun _ => (1 : ℝ)) y ∂maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht₁] with t ht ht'
    have hp := (hU (fun _ => t) (fun _ => ⟨ht, ht'.2.le⟩)).1
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    exact (conv_mass_approx A th (fun i => phT i t) Θ (fun i => (hW i).1) hΘ
      (fun i => ((hR i).2.2 t ht (ht'.2.le.trans (ht₁₀ (hR i).1))).1) (fun i => (hp i).2)).symm
  have h2 := tendsto_nhds_unique hc1 (tendsto_const_nhds.congr' hev)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h2
  exact h2
end GlobalTheory.CompanionTheory.Ar.Giv
