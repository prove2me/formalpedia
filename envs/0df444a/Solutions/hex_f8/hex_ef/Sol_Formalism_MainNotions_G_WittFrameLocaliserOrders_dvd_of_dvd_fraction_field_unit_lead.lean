-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.dvd_of_dvd_fraction_field_unit_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:26.099442+00:00
-- url     : https://prove2.me/submissions/f05ffafc-4f95-47b4-a1d5-d390b79a0223

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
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
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {R0 : Type} [CommRing R0] [IsDomain R0] {σ : Type} (m : MonomialOrder σ)
    (b G : MvPolynomial σ R0) (hb : IsUnit (m.leadingCoeff b))
    (h : MvPolynomial.map (algebraMap R0 (FractionRing R0)) b ∣
      MvPolynomial.map (algebraMap R0 (FractionRing R0)) G) : b ∣ G := by
  have hφ : Function.Injective (algebraMap R0 (FractionRing R0)) := IsFractionRing.injective _ _
  obtain ⟨g, rem, hG, _, hrem⟩ := m.div_single hb G
  by_cases hr0 : rem = 0
  · rw [hG, hr0, add_zero]
    exact Dvd.intro_left g rfl
  exfalso
  have hdr : MvPolynomial.map (algebraMap R0 (FractionRing R0)) b ∣
      MvPolynomial.map (algebraMap R0 (FractionRing R0)) rem := by
    have e : MvPolynomial.map (algebraMap R0 (FractionRing R0)) rem =
        MvPolynomial.map (algebraMap R0 (FractionRing R0)) G -
          MvPolynomial.map (algebraMap R0 (FractionRing R0)) g *
            MvPolynomial.map (algebraMap R0 (FractionRing R0)) b := by
      rw [hG]; simp
    rw [e]
    exact dvd_sub h (Dvd.intro_left _ rfl)
  obtain ⟨q, hq⟩ := hdr
  have hrem0 : MvPolynomial.map (algebraMap R0 (FractionRing R0)) rem ≠ 0 := by
    intro h0
    apply hr0
    exact (MvPolynomial.map_injective _ hφ) (by rw [h0, map_zero])
  have hb0 : MvPolynomial.map (algebraMap R0 (FractionRing R0)) b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hq; exact hrem0 hq
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hrem0 hq
  have hdeg : m.degree (MvPolynomial.map (algebraMap R0 (FractionRing R0)) rem) =
      m.degree (MvPolynomial.map (algebraMap R0 (FractionRing R0)) b) + m.degree q := by
    rw [hq]; exact m.degree_mul hb0 hq0
  have hdb : m.degree (MvPolynomial.map (algebraMap R0 (FractionRing R0)) b) = m.degree b := by
    unfold MonomialOrder.degree
    rw [MvPolynomial.support_map_of_injective _ hφ]
  have hmem : m.degree (MvPolynomial.map (algebraMap R0 (FractionRing R0)) rem) ∈ rem.support := by
    rw [← MvPolynomial.support_map_of_injective rem hφ]
    exact (m.degree_mem_support_iff _).2 hrem0
  apply hrem _ hmem
  rw [hdeg, hdb]
  exact le_self_add
end Formalism.MainNotions.G.WittFrameLocaliserOrders
