-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_mem_line_070da9b0f036
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:41.187913+00:00
-- url     : https://prove2.me/submissions/46e59d35-eff6-48dc-b0fc-e7f180f5354c

import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
import Theorems.hex_80.hex_a2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prodF_isWH_b9e98695915b
import Theorems.hex_d7.hex_be.Thm_P2M_Formalism_BasicNotions_Examples__NZ_wtOf_apply_e66d648ca492
import Theorems.hex_09.hex_be.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eq_of_dom_c9dab0532e12
import Theorems.hex_cf.hex_2f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_bV_dom_471cb26af0f2
import Theorems.hex_d4.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__NZ_bV_top_818d9f791137
import Theorems.hex_10.hex_7d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prodF_smul_b7fd91baf006
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (e : P.Xsp) (he : e ∈ Submodule.span Kf (Set.range (BI P)))
    (hwt : IsWeightedHomogeneous (om P) e (LamTot P)) : ∃ c : Kf, e = c • EV P := by
  classical
  have hBI : ∀ I, BI P I = prodF P (fun v s => bV P v s (I v s)) := fun I => rfl
  have hEV : EV P = prodF P (fun v s => hw Kf le_rfl (nuV P v s)) := rfl
  have hwtI : ∀ I, IsWeightedHomogeneous (om P) (BI P I) (wtOf P (fun v s => rowWt (I v s).1)) := by
    intro I
    rw [hBI]
    apply prodF_isWH
    intro v s
    show IsWeightedHomogeneous _ (bV P v s (I v s)) (rowWt (I v s).1)
    unfold bV
    generalize_proofs hh
    exact hh.choose_spec.1.2.2 (I v s)
  have htop : ∀ I, wtOf P (fun v s => rowWt (I v s).1) = LamTot P →
      BI P I ∈ Submodule.span Kf {EV P} := by
    intro I hI
    have hall : ∀ v s, rowWt (I v s).1 = nuV P v s := by
      intro v
      have hv := eq_of_dom (fun s => rowWt (I v s).1) (fun s => nuV P v s)
        (fun s c => bV_dom P v s (I v s) c) (by
          intro a
          have h1 := congrFun hI (v, a)
          simp only [LamTot, wtOf_apply] at h1
          exact h1)
      exact fun s => congrFun hv s
    have hc : ∀ v s, ∃ c : Kf, bV P v s (I v s) = c • hw Kf le_rfl (nuV P v s) :=
      fun v s => bV_top P v s (I v s) (hall v s)
    choose c hc using hc
    have hF : (fun v s => bV P v s (I v s)) = (fun v s => c v s • hw Kf le_rfl (nuV P v s)) := by
      funext v s
      exact hc v s
    rw [hBI, hF, prodF_smul, ← hEV]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 he
  have hcomp : weightedHomogeneousComponent (om P) (LamTot P) e = e := by
    rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hwt), if_pos rfl]
  have hmem : e ∈ Submodule.span Kf {EV P} := by
    rw [← hcomp, ← hf, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun I _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hI : wtOf P (fun v s => rowWt (I v s).1) = LamTot P
    · have h3 := hwtI I
      rw [hI] at h3
      rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h3), if_pos rfl]
      exact htop I hI
    · rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (hwtI I)), if_neg (Ne.symm hI)]
      exact Submodule.zero_mem _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  exact ⟨c, hc.symm⟩
end Formalism.BasicNotions.Examples₂.NZ
