-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ktopG_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:28.07046+00:00
-- url     : https://prove2.me/submissions/d25ada20-e56a-4dee-8fae-a3753ae693ec

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Theorems.hex_41.hex_ba.Thm_Formalism_L2_SG_Pf_hasSum_prod_offS
import Theorems.hex_b8.hex_00.Thm_Formalism_L2_SG_Pf_hasSum_locF
import Theorems.hex_bd.hex_ce.Thm_Formalism_L2_SG_Pf_locF_summable
import Theorems.hex_12.hex_03.Thm_Formalism_L2_SG_Pf_topTerm_off
import Theorems.hex_48.hex_2c.Thm_Formalism_L2_SG_Pf_bbG_eq_prod
import Theorems.hex_50.hex_9d.Thm_Formalism_L2_SG_Pf_autG_eq_prodS
import Theorems.hex_e2.hex_db.Thm_Formalism_L2_SG_Pf_bbG_zero
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
variable {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p, (D.s.atP p).Fp} {T T' : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {θ0 : ∀ p, Option ((M p).Cls D.R.rS)} {S : Finset (PlF D)} {w w' : Point D.host.E (D.R.rS + 1)}
    (hk : kind w = kind w') (hu : UnramOff M δ T T' θ0 S w) (hu' : UnramOff M δ T T' θ0 S w')
    (hs : ∀ p ∈ S, BBsq M δ T T' p w) (hs' : ∀ p ∈ S, BBsq M δ T T' p w') :
    HasSum (fun θ : {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} =>
      BBG M δ T T' w (kind w) θ.1 * starRingEnd ℂ (BBG M δ T T' w' (kind w) θ.1) / autG M θ.1)
      (KtopG M δ T T' w w') := by
  have hN : ∀ p ∈ S, Summable fun o => ‖locF M δ T T' p w w' o‖ :=
    fun p hp => locF_summable (hs p hp) (hs' p hp)
  have hS : ∀ p ∈ S, HasSum (locF M δ T T' p w w') (KtopP M δ T T' p w w') :=
    fun p hp => hasSum_locF (hN p hp).of_norm
  obtain ⟨hsum, -⟩ := hasSum_prod_offS θ0 (fun p => locF M δ T T' p w w')
    (fun p => KtopP M δ T T' p w w') S hS hN
  have hK : KtopG M δ T T' w w' = ∏ p ∈ S, KtopP M δ T T' p w w' := by
    unfold KtopG
    rw [if_pos hk]
    exact finprod_eq_prod_of_mulSupport_subset _ (fun p hp => by
      by_contra hpS
      exact hp (topTerm_off hu hu' hpS))
  rw [hK]
  let g : OffS θ0 S → {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} := fun θ =>
    ⟨θ.1, S.finite_toSet.subset (fun p hp => by
      by_contra h
      exact hp (θ.2 p h))⟩
  have hg : Function.Injective g := fun a b h =>
    Subtype.ext (congrArg (fun x : {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} => x.1) h)
  have hz : ∀ θ, θ ∉ Set.range g →
      BBG M δ T T' w (kind w) θ.1 * starRingEnd ℂ (BBG M δ T T' w' (kind w) θ.1) / autG M θ.1 = 0 := by
    intro θ hθ
    by_contra hne
    apply hθ
    have hoff : ∀ p ∉ S, θ.1 p = θ0 p := fun p hp => by
      by_contra hpe
      apply hne
      rw [bbG_zero hu θ.2 hp hpe, zero_mul, zero_div]
    exact ⟨⟨θ.1, hoff⟩, rfl⟩
  rw [← hg.hasSum_iff hz]
  convert hsum using 1
  funext θ
  simp only [Function.comp_apply, g]
  rw [bbG_eq_prod hu θ.2 rfl, bbG_eq_prod hu' θ.2 hk.symm, autG_eq_prodS hu θ.2, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  rfl
end Formalism.L2.SG.Pf
