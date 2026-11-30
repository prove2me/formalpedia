-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership.capVal_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:50:29.113703+00:00
-- url     : https://prove2.me/submissions/b8c29127-412a-43a6-96a1-5946bc677cc2

import Definitions.hex_c3.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapValA
import Definitions.hex_aa.hex_b7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapVal
import Theorems.hex_d9.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_capelliC_mem
import Theorems.hex_f0.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_E_mem_clo
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_77.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_inUJ_jAdj
import Theorems.hex_23.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_inUJ_one
import Theorems.hex_2d.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_inner_sig_left
import Theorems.hex_e7.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_opC_coef
import Theorems.hex_b9.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_qdet_opC
import Theorems.hex_dc.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelliCentral
import Theorems.hex_f9.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_isGlRep_iff_glRelR
import Theorems.hex_45.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_capelli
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
theorem _root_.solution : CapValStatement := by
  intro n ε lam _h H _ _ _ σ D E V T μ ι hσ hD _hV _hcas _hVK hμ hcoef _hHC _hgap _hh _hq ω m hm
  set P : ℂ := ∏ t, (ω + ((LemK.thV lam t : ℝ) : ℂ)) with hP
  set C := Capelli.capelliC E ω with hC
  have hΨ : ∀ g, inUJ ε g → S7.PsiM T μ g = opC σ ι g 1 := by
    intro g hg
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun x' => ?_
    obtain ⟨v, rfl⟩ := ι.surjective x
    obtain ⟨v', rfl⟩ := ι.surjective x'
    rw [opC_coef σ ι g 1 v v', ← hcoef g hg v v']
    rfl
  have hval : ∀ g, inUJ ε g → ∀ v v' : V,
      ⟪((v' : D) : H), σ g ((C v : D) : H)⟫_ℂ = P * ⟪((v' : D) : H), σ g ((v : D) : H)⟫_ℂ := by
    intro g hg v v'
    have h1 := S7.psiM_capelli T μ hμ (ω - ((n : ℂ) - 1) / 2) hg
    rw [show ω - ((n : ℂ) - 1) / 2 + ((n : ℂ) - 1) / 2 = ω by ring] at h1
    rw [show Formalism.QuantumDeterminants.capelli ε ω (S7.PsiM T μ) = Formalism.QuantumDeterminants.qdetOp (Formalism.REAL.EabV ε) ω (S7.PsiM T μ)
      from rfl, qdet_opC hσ hD ι hΨ hg ω] at h1
    have h3 : Formalism.QuantumDeterminants.capP (fun s => (lam s : ℂ)) (ω - ((n : ℂ) - 1) / 2) = P := by
      unfold Formalism.QuantumDeterminants.capP
      rw [hP]
      refine Finset.prod_congr rfl fun t _ => ?_
      unfold LemK.thV
      push_cast
      ring
    rw [← opC_coef σ ι g C v v', ← mul_one C, h1, h3, hΨ g hg, _root_.smul_apply,
      inner_smul_right, opC_coef]
    rfl
  have hA : ∀ v : V, C v = P • (v : D) := by
    intro v
    set u : D := C v - P • (v : D) with hu
    have horth : ∀ g, inUJ ε g → ∀ v' : V, ⟪((v' : D) : H), σ g (u : H)⟫_ℂ = 0 := by
      intro g hg v'
      rw [hu, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, inner_sub_right,
        inner_smul_right, hval g hg v v', sub_self]
    let S : Submodule ℂ D := (clo V ε σ).comap D.subtype
    have hSE : ∀ a b, ∀ x ∈ S, E a b x ∈ S := fun a b x hx => E_mem_clo hσ hD a b hx
    have hvS : (v : D) ∈ S := by
      show ((v : D) : H) ∈ clo V ε σ
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, inUJ_one ε, v, v.2, ?_⟩)
      rw [hσ.1.1]
      rfl
    have huS : u ∈ S := S.sub_mem (capelliC_mem E S hSE ω _ hvS) (S.smul_mem P hvS)
    have hle : clo V ε σ ≤ (innerSL ℂ (u : H)).ker := by
      refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
      rw [Submodule.span_le]
      rintro y ⟨g, hg, w, hw, rfl⟩
      have h0 := horth _ (inUJ_jAdj hg) ⟨w, hw⟩
      have h1 : ⟪σ g (w : H), (u : H)⟫_ℂ = 0 := by
        rw [inner_sig_left hσ hg]
        exact h0
      show innerSL ℂ (u : H) (σ g (w : H)) = 0
      rw [innerSL_apply_apply, ← inner_conj_symm, h1, map_zero]
    have hin : innerSL ℂ (u : H) (u : H) = 0 := hle huS
    rw [innerSL_apply_apply] at hin
    have hu0 : u = 0 := by
      have : (u : H) = 0 := inner_self_eq_zero.mp hin
      exact_mod_cast this
    rw [hu, sub_eq_zero] at hu0
    exact hu0
  have hB : genSub E V ≤ LinearMap.ker (C - P • (1 : Module.End ℂ D)) := by
    refine sInf_le ⟨?_, ?_⟩
    · intro x hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      exact hA ⟨x, hx⟩
    · intro a b x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hcomm := Capelli.capelliCentral (Module.End ℂ D) n E ω
        ((Capelli.isGlRep_iff_glRelR E).mp hD.glRep) a b
      have hce : C (E a b x) = E a b (C x) := by
        have := congrArg (fun A : Module.End ℂ D => A x) hcomm.eq
        simpa [Module.End.mul_apply] using this.symm
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hx ⊢
      rw [hce, ← map_smul, ← map_sub, hx, map_zero]
  have hm' := hB hm
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hm'
  exact hm'
end ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
