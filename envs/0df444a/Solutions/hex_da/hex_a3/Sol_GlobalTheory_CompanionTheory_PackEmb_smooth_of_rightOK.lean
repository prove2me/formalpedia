-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PackEmb.smooth_of_rightOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:53.311447+00:00
-- url     : https://prove2.me/submissions/816ce483-d2cb-4667-8dea-4dec09b43cb2

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Definitions.hex_1c.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ToL2CongrOnUnitaryBis
import Theorems.hex_b4.hex_87.Thm_GlobalTheory_CompanionTheory_PackEmb_eab_of_rightOK
import Theorems.hex_06.hex_c9.Thm_GlobalTheory_CompanionTheory_PackEmb_chain
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eabV_congr
import Theorems.hex_b8.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eab_eq
import Theorems.hex_f8.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_slm_exists_ret
import Theorems.hex_bf.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_slm_mat
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PackEmb
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.RightRule
variable {n : ℕ} {ε : Fin n → Bool}
open Filter Topology Asymptotics Set
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.PackEmb
theorem _root_.solution {X : GMod n} {c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)} (hR : RightOK ε X c)
    (hC : ContOK ε X c) (u : X.V) : Formalism.REAL.SmoothOnG ε (c u) := by
  intro g0 hg0
  obtain ⟨V, γ, hV, hg0V, hγ, hγU, hγid⟩ := slm_exists_ret ε hg0
  let P : (Matrix (Fin n) (Fin n) ℂ → ℂ) → Prop := fun F => ∃ v, ∀ g, Formalism.REAL.inUJ ε g → F g = c v g
  let Φ : (Matrix (Fin n) (Fin n) ℂ → ℂ) → Matrix (Fin n) (Fin n) ℂ → ℂ := fun F q => F (γ q)
  have hEv : ∀ (F : Matrix (Fin n) (Fin n) ℂ → ℂ) (v : X.V), (∀ g, Formalism.REAL.inUJ ε g → F g = c v g) →
      ∀ a b g, Formalism.REAL.inUJ ε g → Formalism.REAL.Eab ε a b F g = c (X.E a b v) g := by
    intro F v hv a b g hg
    rw [icx_eab_eq, icx_eabV_congr hv a b hg, ← icx_eab_eq]
    exact eab_of_rightOK hR a b v hg
  have hP : ∀ F, P F → ∀ a b, P (Formalism.REAL.Eab ε a b F) := by
    rintro F ⟨v, hv⟩ a b
    exact ⟨X.E a b v, hEv F v hv a b⟩
  have hcont : ∀ F, P F → ContinuousOn (Φ F) V := by
    rintro F ⟨v, hv⟩
    exact ((hC v).comp hγ.continuousOn (fun q hq => hγU q hq)).congr fun q hq => hv _ (hγU q hq)
  have hint : ∀ F, P F → ∀ q ∈ V, ∃ δ > 0, ∀ W : Matrix (Fin n) (Fin n) ℂ, ‖W‖ < δ → ∀ B : ℝ,
      (∀ s ∈ Ioc (0:ℝ) 1, ‖(∑ a, ∑ b, ((slmJi ε (γ (q + s • W)) * fderiv ℝ γ (q + s • W) W) a b) •
          Φ (Formalism.REAL.Eab ε a b F) (q + s • W)) -
          ∑ a, ∑ b, ((slmJi ε (γ q) * fderiv ℝ γ q W) a b) • Φ (Formalism.REAL.Eab ε a b F) q‖ ≤ B) →
      ‖Φ F (q + W) - Φ F q - ∑ a, ∑ b, ((slmJi ε (γ q) * fderiv ℝ γ q W) a b) • Φ (Formalism.REAL.Eab ε a b F) q‖ ≤ B := by
    rintro F ⟨v, hv⟩ q hq
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV q hq
    refine ⟨δ, hδ, fun W hW B hB => ?_⟩
    have hseg : ∀ s ∈ Icc (0:ℝ) 1, q + s • W ∈ V := by
      intro s hs
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      calc s * ‖W‖ ≤ 1 * ‖W‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ < δ := by rw [one_mul]; exact hW
    set Dv : Matrix (Fin n) (Fin n) ℂ → ℂ := fun q' =>
      ∑ a, ∑ b, ((slmJi ε (γ q') * fderiv ℝ γ q' W) a b) • Φ (Formalism.REAL.Eab ε a b F) q' with hDv
    have hder : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun t : ℝ => Φ F (q + t • W)) (Dv (q + s • W)) s := by
      intro s hs
      have hq' := hseg s hs
      have hdγ : HasFDerivAt γ (fderiv ℝ γ (q + s • W)) (q + s • W) :=
        ((hγ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hq')).hasFDerivAt
      have hline := ((hasDerivAt_id' s).smul_const W).const_add q
      simp only [one_smul] at hline
      have hc1 : HasDerivAt (fun t => γ (q + t • W)) (fderiv ℝ γ (q + s • W) W) s :=
        hdγ.comp_hasDerivAt s hline
      have hcU : ∀ᶠ t in 𝓝 s, Formalism.REAL.inUJ ε (γ (q + t • W)) := by
        filter_upwards [hline.continuousAt.preimage_mem_nhds (hV.mem_nhds hq')] with t ht
        exact hγU _ ht
      have h := chain hR hC v hc1 hcU
      have hev : (fun t : ℝ => Φ F (q + t • W)) =ᶠ[𝓝 s] fun t => c v (γ (q + t • W)) := by
        filter_upwards [hcU] with t ht using hv _ ht
      refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [smul_eq_mul]
      exact congrArg _ (hEv F v hv a b _ (hγU _ hq')).symm
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 1 ⟨zero_lt_one, le_rfl⟩)
    have h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t : ℝ => Φ F (q + t • W) - t • Dv q)
        (Dv (q + t • W) - Dv q) (Icc (0:ℝ) 1) t := by
      intro t ht
      exact (((hder t ht).sub ((hasDerivAt_id' t).smul_const (Dv q))).congr_deriv (by simp)).hasDerivWithinAt
    have h2 : ∀ t ∈ Icc (0:ℝ) 1, ‖Dv (q + t • W) - Dv q‖ ≤ B := by
      intro t ht
      rcases ht.1.eq_or_lt with h0 | h0
      · simp [← h0, hB0]
      · exact hB t ⟨h0, ht.2⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (convex_Icc 0 1)
      (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1) (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ Icc (0:ℝ) 1)
    simp only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one] at hmv
    rw [sub_right_comm] at hmv
    exact hmv
  refine ⟨V, Φ (c u), hV, hg0V, slm_mat hV hγ (slm_mc hγ) Φ P (Formalism.REAL.Eab ε) hP hcont hint (c u) ⟨u, fun _ _ => rfl⟩,
    fun g hgV hgU => ?_⟩
  show c u g = c u (γ g)
  rw [hγid g hgV hgU]
end GlobalTheory.CompanionTheory.PackEmb
