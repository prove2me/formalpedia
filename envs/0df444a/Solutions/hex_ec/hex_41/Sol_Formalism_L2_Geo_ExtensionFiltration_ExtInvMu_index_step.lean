-- Prove2me | solution 1 for Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.index_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:01:19.109673+00:00
-- url     : https://prove2.me/submissions/cd79ca78-f219-4530-bdbd-24924e41dccc

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Theorems.hex_24.hex_de.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_relIndex_sup_span
import Theorems.hex_fe.hex_e7.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_base_change_emb_smul
import Theorems.hex_47.hex_47.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_ext_sup_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Module NumberField TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.ExtensionFiltration Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  (K' : Type) [Field K'] [NumberField K'] [StarRing K'] [Algebra K K']
namespace Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
theorem _root_.solution (A : HLat K) (P : Submodule (𝓞 K) A.V) (x : A.V)
    (h : P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 K) {x}).toAddSubgroup ≠ 0) :
    (ext K' A P).toAddSubgroup.relIndex (ext K' A (P ⊔ Submodule.span (𝓞 K) {x})).toAddSubgroup ≠ 0 ∧
    (ext K' A P).toAddSubgroup.relIndex (ext K' A (P ⊔ Submodule.span (𝓞 K) {x})).toAddSubgroup ≤
      P.toAddSubgroup.relIndex (P ⊔ Submodule.span (𝓞 K) {x}).toAddSubgroup ^ finrank K K' := by
  rw [ext_sup_span, relIndex_sup_span, relIndex_sup_span] at *
  set I : Ideal (𝓞 K) := P.comap (LinearMap.toSpanSingleton (𝓞 K) A.V x) with hI
  set I' : Ideal (𝓞 K') := (ext K' A P).comap
    (LinearMap.toSpanSingleton (𝓞 K') (baseChange K' A).V (e1 K' A x)) with hI'
  have hle : I.map (algebraMap (𝓞 K) (𝓞 K')) ≤ I' := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [hI', Ideal.mem_comap, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
    rw [← base_change_emb_smul]
    exact Submodule.subset_span ⟨a • x, ha, rfl⟩
  have hn : (I.map (algebraMap (𝓞 K) (𝓞 K'))).toAddSubgroup.index =
      I.toAddSubgroup.index ^ finrank K K' := by
    have := Ideal.absNorm_algebraMap (𝓞 K) (𝓞 K') I
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply] at this
    rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 K') K']
    exact this
  have hd := AddSubgroup.index_dvd_of_le (show (I.map (algebraMap (𝓞 K) (𝓞 K'))).toAddSubgroup ≤
    I'.toAddSubgroup from hle)
  rw [hn] at hd
  have hpos : 0 < I.toAddSubgroup.index ^ finrank K K' := pow_pos (Nat.pos_of_ne_zero h) _
  refine ⟨fun h0 => ?_, Nat.le_of_dvd hpos hd⟩
  rw [h0, zero_dvd_iff] at hd
  exact hpos.ne' hd
end Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
