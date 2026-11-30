-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviChain.lF_bd_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:40:24.917031+00:00
-- url     : https://prove2.me/submissions/135df12a-6cf5-48ef-a687-c3a936dc8555

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
import Theorems.hex_ae.hex_42.Thm_GlobalTheory_CompanionTheory_LeviChain_cT_pos
import Theorems.hex_97.hex_37.Thm_GlobalTheory_CompanionTheory_LeviChain_dT_pos
import Theorems.hex_48.hex_9b.Thm_GlobalTheory_CompanionTheory_LeviChain_cT_neg
import Theorems.hex_f1.hex_b9.Thm_GlobalTheory_CompanionTheory_LeviChain_dT_neg
import Theorems.hex_34.hex_99.Thm_GlobalTheory_CompanionTheory_LeviChain_bd_eq
import Theorems.hex_71.hex_61.Thm_GlobalTheory_CompanionTheory_LeviChain_Dl_mem
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_CompanionTheory_LeviChain_Th_mem
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_CompanionTheory_LeviChain_lF_eq
import Theorems.hex_ab.hex_16.Thm_GlobalTheory_CompanionTheory_LeviChain_glRel_LT
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_73.hex_34.Thm_CompanionTheory_D_LK_Car_ann_ann
import Theorems.hex_57.hex_5c.Thm_CompanionTheory_D_LK_Car_ann_cre
import Theorems.hex_aa.hex_35.Thm_CompanionTheory_D_LK_Car_cre_cre
import Theorems.hex_35.hex_65.Thm_CompanionTheory_D_LK_lift_ann
import Theorems.hex_e1.hex_86.Thm_CompanionTheory_D_LK_lift_cre
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a8.hex_3e.Thm_GlobalTheory_T_canonical_anticommutation_relations_consequence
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
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory.CompanionTheory.LeviChain
namespace GlobalTheory.CompanionTheory.LeviChain
theorem _root_.solution : ∀ (n : ℕ) (lev : Fin n → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (E : Fin n → Fin n → Module.End ℂ V),
    Monotone lev → GlRel E → ∀ p q : Fin n, lev p = lev q → ∀ x : Cn n V, SuppIn (inU lev) x →
      lF E p q (bd (allT n) E x) = bd (allT n) E (lF E p q x) := by
  intro n lev V _ _ E hm hE p q hpq x hx
  have hx' : x ∈ SU V lev := hx
  have hc := GlobalTheory.T.canonical_anticommutation_relations_consequence n (Module.End ℂ (Cn n V)) (tau lev) (cT lev) (dT lev) (LT E) p q
    (fun a b a' b' => by
      by_cases h : tau lev a b
      · by_cases h' : tau lev a' b'
        · rw [cT_pos h, cT_pos h']; exact CompanionTheory.D.LK.Car.ann_ann _ _
        · rw [cT_neg h']; simp
      · rw [cT_neg h]; simp)
    (fun a b a' b' => by
      by_cases h : tau lev a b
      · by_cases h' : tau lev a' b'
        · rw [dT_pos h, dT_pos h']; exact CompanionTheory.D.LK.Car.cre_cre _ _
        · rw [dT_neg h']; simp
      · rw [dT_neg h]; simp)
    (fun a b a' b' => by
      by_cases h : tau lev a b
      · by_cases h' : tau lev a' b'
        · rw [cT_pos h, dT_pos h', CompanionTheory.D.LK.Car.ann_cre]
          by_cases e : a = a' ∧ b = b'
          · obtain ⟨rfl, rfl⟩ := e
            simp [h]
          · rw [if_neg, if_neg]
            · exact fun t => e ⟨t.1, t.2.1⟩
            · intro t
              have := congrArg Subtype.val t
              simp only [Prod.mk.injEq] at this
              exact e this
        · rw [dT_neg h', if_neg]
          · simp
          · rintro ⟨rfl, rfl, t⟩
            exact h' t
      · rw [cT_neg h, if_neg (fun t => h t.2.2)]; simp)
    (fun a b h => cT_neg h) (fun a b h => dT_neg h)
    (fun b => ⟨fun h => ⟨hm.reflect_lt (by rw [← hpq] at *; exact h.2), by rw [← hpq]; exact h.2⟩,
      fun h => ⟨hm.reflect_lt (by rw [hpq]; exact h.2), by rw [hpq]; exact h.2⟩⟩)
    (fun a => ⟨fun h => ⟨hm.reflect_lt (by rw [← hpq]; exact h.2), by rw [← hpq]; exact h.2⟩,
      fun h => ⟨hm.reflect_lt (by rw [hpq]; exact h.2), by rw [hpq]; exact h.2⟩⟩)
    (fun a b a' b' => by
      by_cases h : tau lev a' b'
      · rw [cT_pos h]
        exact LinearMap.ext fun y => CompanionTheory.D.LK.lift_ann _ _ y
      · rw [cT_neg h]; exact Commute.zero_right _)
    (fun a b a' b' => by
      by_cases h : tau lev a' b'
      · rw [dT_pos h]
        exact LinearMap.ext fun y => CompanionTheory.D.LK.lift_cre _ _ y
      · rw [dT_neg h]; exact Commute.zero_right _)
    (fun a b => glRel_LT hE p q a b)
  rw [bd_eq E hx', lF_eq hm E hpq (Dl_mem E hx'), lF_eq hm E hpq hx', bd_eq E (Th_mem E p q hx')]
  exact LinearMap.congr_fun hc.eq x
end GlobalTheory.CompanionTheory.LeviChain
