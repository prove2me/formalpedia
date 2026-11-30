-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_pack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:25:35.466279+00:00
-- url     : https://prove2.me/submissions/9a6d0307-0ce5-412f-9f91-f06c793fdffc

import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_ee.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndHsLeDist
import Theorems.hex_b1.hex_67.Thm_Formalism_MainNotions_LeviCoordinates_cnd_norm_vec
import Theorems.hex_6c.hex_31.Thm_Formalism_MainNotions_LeviCoordinates_cnd_vec_sub
import Theorems.hex_30.hex_0b.Thm_Formalism_MainNotions_LeviCoordinates_cnd_finrank
import Theorems.hex_ba.hex_64.Thm_Formalism_MainNotions_LeviCoordinates_cnd_hs_le_dist
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_ed.hex_d9.Thm_Formalism_SA_P_packing_count_geometric_mean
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {X : CData} (S : CSize X) (hn : 1 ≤ X.I.n) (hst : S.Strata) (hsep : S.SepStep) : S.PackCount := by
  classical
  intro x r hr T hT
  have hτ := (hst.2.2.2.2.2.1 x).1
  have hτ2 : 0 < S.tau1 x ^ 2 := by positivity
  set p : X.I.GFset → (∀ _ : InfinitePlace X.I.F, cnd_V X.I.n) := fun γ v => cnd_vec (cnd_pt X x γ v) with hp
  have hsepP : ∀ γ ∈ T, ∀ γ' ∈ T, γ ≠ γ' → S.tau1 x ^ 2 ≤
      (∏ v, ‖p γ v - p γ' v‖) ^ ((1 : ℝ) / (Fintype.card (InfinitePlace X.I.F) : ℝ)) := by
    intro γ hγ γ' hγ' hne
    have := hsep x γ γ' hne (hT γ hγ).1 (hT γ' hγ').1
    simpa only [hp, cnd_vec_sub, cnd_norm_vec] using this
  have hcard : (0 : ℝ) < (Fintype.card (InfinitePlace X.I.F) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hinj : Set.InjOn p (T : Set X.I.GFset) := by
    intro γ hγ γ' hγ' h
    by_contra hne
    have h1 := hsepP γ hγ γ' hγ' hne
    rw [h] at h1
    have hz : (∏ v : InfinitePlace X.I.F, ‖p γ' v - p γ' v‖) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary _)) (by rw [sub_self, norm_zero])
    rw [hz, Real.zero_rpow (by positivity)] at h1
    linarith
  have hs : 0 < Real.sqrt (X.I.n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h := Formalism.SA.P.packing_count_geometric_mean (InfinitePlace X.I.F) (fun _ => cnd_V X.I.n) (2 * X.I.n ^ 2)
    (fun _ => cnd_finrank X.I.n) (T.image p) (S.tau1 x ^ 2) (fun v => Real.sqrt (X.I.n : ℝ) * Real.exp (r v)) hτ2
    (fun v => mul_pos hs (Real.exp_pos _))
    (by
      intro a ha b hb hab
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.1 hb
      exact hsepP γ hγ γ' hγ' (fun e => hab (by rw [e])))
    (by
      intro a ha v
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 ha
      show ‖cnd_vec (cnd_pt X x γ v)‖ ≤ _
      rw [cnd_norm_vec]
      refine le_trans (cnd_hs_le_dist (X.I.ε v) _) ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((hT γ hγ).2 v)) hs.le)
  rw [Finset.card_image_of_injOn hinj] at h
  exact h
end Formalism.MainNotions.LeviCoordinates
