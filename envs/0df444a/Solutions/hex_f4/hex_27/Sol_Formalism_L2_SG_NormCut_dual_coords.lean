-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.dual_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:12.99418+00:00
-- url     : https://prove2.me/submissions/72283f92-8021-4e75-b5de-86983f426f95

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_21.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DualCoords
import Theorems.hex_a6.hex_bb.Thm_Formalism_L2_SG_NormCut_reference_repr_mem_lattice
import Theorems.hex_fe.hex_22.Thm_Formalism_L2_SG_NormCut_T_gen
import Theorems.hex_6b.hex_dc.Thm_Formalism_L2_SG_NormCut_Z_of_sym
import Theorems.hex_c0.hex_bc.Thm_Formalism_L2_SG_NormCut_Z0
import Theorems.hex_5b.hex_a4.Thm_Formalism_L2_SG_NormCut_hA_bw_bw
import Theorems.hex_3c.hex_56.Thm_Formalism_L2_SG_NormCut_hA_bwd_bwd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open scoped Classical ComplexConjugate TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.NormCut
theorem _root_.solution {v : VA X.B.I} (hv : v ∈ X.B.I.Lf) : v - repr0 X v ∈ mL X.B.I X.B.g := by
  have hinv : ∀ t, sigA X.B.I (sigA X.B.I t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      first
        | simp [sigA, Formalism.UG.sigR, Formalism.BasicNotions.CMData.sig]
        | (show TensorProduct.tmul X.B.I.F (X.B.I.cm.sig (X.B.I.cm.sig a)) b = TensorProduct.tmul X.B.I.F a b
           rw [show X.B.I.cm.sig (X.B.I.cm.sig a) = a from star_star a])
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have zsym : ∀ u w : VA X.B.I, ZMod' X.B.I X.B.g (hA X.B.I w u) → ZMod' X.B.I X.B.g (hA X.B.I u w - 0) := by
    intro u w h
    apply Z_of_sym X
    rw [map_zero, sub_zero]
    exact h
  have zz : ZMod' X.B.I X.B.g ((0 : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) - 0) := ⟨0, zero_mem _, by simp⟩
  have hmL : mL X.B.I X.B.g ≤ ReprSub X := by
    unfold mL
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    show _ - repr0 X _ ∈ mL X.B.I X.B.g
    rw [reference_repr_smul, ← smul_sub]
    unfold mL
    exact Submodule.subset_span ⟨x - repr0 X x, sub_mem hx (reference_repr_mem_lattice X hx), rfl⟩
  have hS : Set.range X.e0 ∪ Set.range X.f0 ∪ {X.z0} ∪ Set.range X.bw ∪ Set.range X.bwd ⊆ ReprSub X := by
    rintro _ ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | rfl) | ⟨l, rfl⟩) | ⟨l, rfl⟩)
    · refine T_gen X (X.e0 a) (fun a' => if a' = a then 1 else 0) 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_
      · simp [ite_smul]
      · intro a'
        apply Z_of_sym X
        have e : sigA X.B.I (if a' = a then 1 else 0) = if a = a' then 1 else 0 := by
          by_cases h : a = a'
          · subst h
            simp
          · simp [h, Ne.symm h]
        rw [e]
        exact (X.gramIntegral a a').2.2
      · exact fun a' => Z0 X (X.gramIntegral a' a).1
      · exact zsym _ _ ((X.formsAtZero.2 a).1)
      · exact fun l => zsym _ _ (((X.weightVectorsIntegral l).2.2 a).2.2.1)
      · exact fun l => zsym _ _ (((X.weightVectorsIntegral l).2.2 a).1)
    · refine T_gen X (X.f0 a) 0 (fun a' => if a' = a then 1 else 0) 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_
      · simp [ite_smul]
      · exact fun a' => Z0 X (X.gramIntegral a' a).2.1
      · exact fun a' => (X.gramIntegral a' a).2.2
      · exact zsym _ _ ((X.formsAtZero.2 a).2)
      · exact fun l => zsym _ _ (((X.weightVectorsIntegral l).2.2 a).2.2.2)
      · exact fun l => zsym _ _ (((X.weightVectorsIntegral l).2.2 a).2.1)
    · refine T_gen X X.z0 0 0 (-1) 0 0 ?_ ?_ ?_ ?_ ?_ ?_
      · simp
      · exact fun a' => Z0 X ((X.formsAtZero.2 a').2)
      · exact fun a' => Z0 X ((X.formsAtZero.2 a').1)
      · rw [sub_neg_eq_add]
        exact X.formsAtZero.1
      · exact fun l => zsym _ _ ((X.weightVectorsIntegral l).2.1)
      · exact fun l => zsym _ _ ((X.weightVectorsIntegral l).1)
    · refine T_gen X (X.bw l) 0 0 0 (fun l' => if l' = l then X.ew else 0) 0 ?_ ?_ ?_ ?_ ?_ ?_
      · have hw := X.bw_w l
        simpa [ite_smul] using hw
      · exact fun a' => Z0 X (((X.weightVectorsIntegral l).2.2 a').2.1)
      · exact fun a' => Z0 X (((X.weightVectorsIntegral l).2.2 a').1)
      · exact Z0 X ((X.weightVectorsIntegral l).1)
      · exact fun l' => X.bw_dual l' l
      · intro l'
        rw [hA_bw_bw]
        exact zz
    · refine T_gen X (X.bwd l) 0 0 0 0 (fun l' => if l' = l then sigA X.B.I X.ew else 0) ?_ ?_ ?_ ?_ ?_ ?_
      · have hw := X.bwd_w l
        simpa [ite_smul] using hw
      · exact fun a' => Z0 X (((X.weightVectorsIntegral l).2.2 a').2.2.2)
      · exact fun a' => Z0 X (((X.weightVectorsIntegral l).2.2 a').2.2.1)
      · exact Z0 X ((X.weightVectorsIntegral l).2.1)
      · intro l'
        rw [hA_bwd_bwd]
        exact zz
      · intro l'
        apply Z_of_sym X
        have e : sigA X.B.I (if l' = l then sigA X.B.I X.ew else 0) = if l = l' then X.ew else 0 := by
          by_cases h : l = l'
          · subst h
            simp [hinv]
          · simp [h, Ne.symm h]
        rw [e]
        exact X.bw_dual l l'
  have hle : Submodule.span (IntAf X.B.I.F X.B.I.E)
      (Set.range X.e0 ∪ Set.range X.f0 ∪ {X.z0} ∪ Set.range X.bw ∪ Set.range X.bwd) ⊔ mL X.B.I X.B.g ≤ ReprSub X :=
    sup_le (Submodule.span_le.2 hS) hmL
  exact hle (X.latticeSpan v hv)
end Formalism.L2.SG.NormCut
