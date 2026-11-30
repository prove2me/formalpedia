-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.weyl_sandwich_of_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:14.331813+00:00
-- url     : https://prove2.me/submissions/236642ce-9e72-41ab-83cd-8f69a0eb24a5

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_7a.hex_a5.Thm_Formalism_MainNotions_G_Joints_tensorLat_smul
import Theorems.hex_09.hex_25.Thm_Formalism_MainNotions_G_Joints_tenV_smul
import Theorems.hex_fa.hex_cc.Thm_Formalism_MainNotions_G_Joints_funMod_smul
import Theorems.hex_c3.hex_26.Thm_Formalism_MainNotions_G_Joints_fk_logb_ge_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (Ce : ℝ) (hCe : 0 ≤ Ce) (hEp : EpDef X Ce)
    (hW : WeylSandwichG D) (hE : ExpBoundG D X) : Formalism.MainNotions.AuxBlock8.adm9 D L X Ce := by
  refine ⟨fun p hp hpa => hEp.le p hCe (fk_logb_ge_one D L p hp hpa), fun u w hg _ => ?_⟩

  have hv : ∀ (L : (D.gat u w hg).P.Tup) (v : Fin (D.gat u w hg).P.nV), ∀ x ∈ Hten (D.gat u w hg).O ((D.gat u w hg).P.lam0 v) (fun s => extO (D.gat u w hg).O ((D.gat u w hg).P.ι v) ((D.gat u w hg).P.σ v) s.val (L v)),
      (∏ s : Fin ((D.gat u w hg).P.n' v), (((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s))) • x ∈
        HtenW (D.gat u w hg).O ((D.gat u w hg).P.lam0 v) (fun s => extO (D.gat u w hg).O ((D.gat u w hg).P.ι v) ((D.gat u w hg).P.σ v) s.val (L v)) := by
    intro L v
    exact tensorLat_smul _ _ _ fun s x hx => (hW u w hg (D.gat u w hg).P.m _ _).1 x hx
  have hv' : ∀ (L : (D.gat u w hg).P.Tup) (v : Fin (D.gat u w hg).P.nV), ∀ x ∈ HtenW (D.gat u w hg).O ((D.gat u w hg).P.lam0 v) (fun s => extO (D.gat u w hg).O ((D.gat u w hg).P.ι v) ((D.gat u w hg).P.σ v) s.val (L v)),
      (∏ _s : Fin ((D.gat u w hg).P.n' v), (1 : (D.gat u w hg).O)) • x ∈
        Hten (D.gat u w hg).O ((D.gat u w hg).P.lam0 v) (fun s => extO (D.gat u w hg).O ((D.gat u w hg).P.ι v) ((D.gat u w hg).P.σ v) s.val (L v)) := by
    intro L v
    exact tensorLat_smul _ _ _ fun s x hx => by rw [one_smul]; exact (hW u w hg (D.gat u w hg).P.m _ _).2 hx
  have hT : ∀ L : (D.gat u w hg).P.Tup, ∀ x ∈ (D.gat u w hg).P.Htup L,
      (∏ v, ∏ s : Fin ((D.gat u w hg).P.n' v), (((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s))) • x ∈ (D.gat u w hg).P.HtupW L :=
    fun L => tenV_smul (D.gat u w hg).P _ _ _ fun v x hx => hv L v x hx
  have hT' : ∀ L : (D.gat u w hg).P.Tup, ∀ x ∈ (D.gat u w hg).P.HtupW L, (∏ _v : Fin (D.gat u w hg).P.nV, ∏ _s : Fin ((D.gat u w hg).P.n' _v), (1 : (D.gat u w hg).O)) • x ∈ (D.gat u w hg).P.Htup L :=
    fun L => tenV_smul (D.gat u w hg).P _ _ _ fun v x hx => hv' L v x hx
  have hprod : (∏ v, ∏ s : Fin ((D.gat u w hg).P.n' v), (((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s))) =
      ((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ (∑ v, ∑ s : Fin ((D.gat u w hg).P.n' v), wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s)) := by
    simp only [Finset.prod_pow_eq_pow_sum]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hE u w hg)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    show (((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ X.ep (D.what₂.places.resChar w)) • F ∈ (D.gat u w hg).M
    rw [hk, pow_add, mul_comm, mul_smul]
    have : (((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ (∑ v, ∑ s : Fin ((D.gat u w hg).P.n' v), wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s))) • F ∈ (D.gat u w hg).M := by
      rw [GAtP.M, GAtP.funMod, Submodule.mem_pi]
      intro i _
      rw [← hprod]
      exact funMod_smul ((D.gat u w hg).lev i) _ _ _ (fun L _ x hx => hT L x hx) (F i) ((Submodule.mem_pi.1 hF) i (Set.mem_univ _))
    exact Submodule.smul_mem _ _ this
  · intro F hF
    rw [GAtP.Mna, GAtP.funMod, Submodule.mem_pi]
    intro i _
    have := funMod_smul ((D.gat u w hg).lev i) _ _ (∏ _v : Fin (D.gat u w hg).P.nV, ∏ _s : Fin ((D.gat u w hg).P.n' _v), (1 : (D.gat u w hg).O)) (fun L _ x hx => hT' L x hx)
      (F i) ((Submodule.mem_pi.1 hF) i (Set.mem_univ _))
    simpa using this
end Formalism.MainNotions.G.Joints
