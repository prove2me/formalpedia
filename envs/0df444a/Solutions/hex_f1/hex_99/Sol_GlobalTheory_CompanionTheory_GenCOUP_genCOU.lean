-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.genCOU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:41.563669+00:00
-- url     : https://prove2.me/submissions/7e3ffeb8-59df-496a-a0b1-3d2917a07beb

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_9c.hex_dd.Thm_GlobalTheory_CompanionTheory_GenCOUP_deg_of
import Theorems.hex_b2.hex_48.Thm_GlobalTheory_CompanionTheory_GenCOUP_supp_of
import Theorems.hex_ab.hex_10.Thm_GlobalTheory_CompanionTheory_GenCOUP_deg_sub
import Theorems.hex_36.hex_ff.Thm_GlobalTheory_CompanionTheory_GenCOUP_supp_sub
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_CompanionTheory_GenCOUP_bd_deg
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_CompanionTheory_GenCOUP_bd_supp
import Theorems.hex_6e.hex_ed.Thm_GlobalTheory_CompanionTheory_GenCOUP_lift_evLc
import Theorems.hex_8b.hex_29.Thm_GlobalTheory_CompanionTheory_GenCOUP_lift_ev
import Theorems.hex_e0.hex_0e.Thm_GlobalTheory_CompanionTheory_GenCOUP_bd_lift_comm
import Theorems.hex_06.hex_ed.Thm_GlobalTheory_CompanionTheory_GenCOUP_evaluation_lift_degree_zero
import Theorems.hex_07.hex_9f.Thm_GlobalTheory_CompanionTheory_GenCOUP_coverU
import Theorems.hex_3e.hex_37.Thm_GlobalTheory_CompanionTheory_GenCOUP_evLc_facts
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_41.hex_db.Thm_CompanionTheory_D_LK_Car_ann_apply
import Theorems.hex_36.hex_90.Thm_CompanionTheory_D_LK_Car_cre_apply
import Theorems.hex_35.hex_89.Thm_CompanionTheory_D_LK_bd_apply
import Theorems.hex_43.hex_c7.Thm_CompanionTheory_D_LK_koszul_differential_sq_zero
import Theorems.hex_fd.hex_b6.Thm_CompanionTheory_D_LK_lift_bd
import Theorems.hex_ee.hex_b4.Thm_CompanionTheory_D_Upq_Sm_IsSm_zero
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_4d.hex_3f.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_sum_eq_zero
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_60.hex_df.Thm_GlobalTheory_CompanionTheory_CasselmanOsborne_bd_apply
import Theorems.hex_a8.hex_27.Thm_GlobalTheory_CompanionTheory_CasselmanOsborne_lift_bd
import Theorems.hex_eb.hex_5e.Thm_GlobalTheory_CompanionTheory_ChainCAR_ann_apply
import Theorems.hex_52.hex_02.Thm_GlobalTheory_CompanionTheory_ChainCAR_cre_apply
import Theorems.hex_cd.hex_cd.Thm_GlobalTheory_CompanionTheory_HCdecomp_Low_zero
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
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
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution : GenCOU := by
  intro n lev a b hlev hab V _ _ E hE j
  induction j generalizing V with
  | zero =>
    intro x hs hd _
    obtain ⟨w, hw⟩ := (hab V E hE).2 (x ∅)
    let w' : Cn n V := fun A => ∑ i : Pos n, if inU lev i ∧ A = {i} then w i else 0
    have key : ∀ A, w' A ≠ 0 → ∃ i : Pos n, inU lev i ∧ A = {i} := fun A hA => by
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hA
      by_contra hc
      exact hi (if_neg fun h => hc ⟨i, h⟩)
    have hw1 : SuppIn (inU lev) w' := fun A hA l hl => by
      obtain ⟨i, h1, rfl⟩ := key A hA
      rw [mem_singleton.1 hl]
      exact h1
    have hw2 : CompanionTheory.RgExh.U.Deg (0 + 1) w' := fun A hA => by
      obtain ⟨i, h1, rfl⟩ := key A hA
      simp
    refine ⟨w', hw1, hw2, funext fun A => ?_⟩
    rw [(evaluation_lift_degree_zero lev E b x hd).2]
    by_cases hA : A = ∅
    · subst hA
      rw [Pi.sub_apply, lift_apply, lift_apply, hw, bd_apply, Finset.sum_eq_zero (s := univ)
        (f := fun i => ∑ j : Pos n, ∑ k : Pos n, if Tri (allT n) i j k then cre k (ann j (ann i w')) ∅ else 0), add_zero]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_pos rfl, ann_apply, if_neg (notMem_empty i)]
        have e0 : sg i (∅ : Finset (Pos n)) = 1 := by simp [sg]
        have e1 : w' (insert i ∅) = if inU lev i then w i else 0 := by
          simp only [w']
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            refine if_neg fun h => hk ?_
            have := h.2
            simp only [insert_empty_eq, singleton_inj] at this
            exact this.symm
          · simp
        rw [e0, one_smul, e1]
        split_ifs
        · rfl
        · simp
      · refine fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · simp [cre_apply]
        · rfl
    · have e : x A = 0 := by
        by_contra h
        exact hA (card_eq_zero.1 (hd A h))
      rw [Pi.sub_apply, lift_apply, lift_apply, e, map_zero, map_zero, sub_zero]
      by_contra h
      exact hA (card_eq_zero.1 (bd_deg E hw2 A (Ne.symm h)))
  | succ j ih =>
    intro x hs hd hc
    obtain ⟨Y, _, _, EY, π, hY, hsurj, hπ, hac⟩ := coverU lev E hE
    have hK : ∀ a b, ∀ y ∈ LinearMap.ker π, EY a b y ∈ LinearMap.ker π := by
      intro a b y hy
      rw [LinearMap.mem_ker] at hy ⊢
      rw [hπ, hy, map_zero]
    let EK : Fin n → Fin n → Module.End ℂ (LinearMap.ker π) := fun a b => (EY a b).restrict (hK a b)
    have hι : ∀ a b y, (LinearMap.ker π).subtype (EK a b y) = EY a b ((LinearMap.ker π).subtype y) :=
      fun _ _ _ => rfl
    have hEK : GlRel EK := by
      intro a b c d
      ext y
      have := LinearMap.congr_fun (hY a b c d) (y : Y)
      split_ifs at this ⊢ <;> simpa [EK] using this
    classical
    let x' : Cn n Y := fun A => if x A = 0 then 0 else (hsurj (x A)).choose
    have hz : ∀ A, x A = 0 → x' A = 0 := fun A h => if_pos h
    have hx's : SuppIn (inU lev) x' := supp_of hs hz
    have hx'd : CompanionTheory.RgExh.U.Deg (j + 1) x' := deg_of _ hd hz
    have hπx : lift n π x' = x := by
      funext A
      by_cases hA : x A = 0
      · simp [x', hA]
      · simp only [lift_apply, x', if_neg hA]
        exact (hsurj (x A)).choose_spec
    have hy : ∀ A, bd (allT n) EY x' A ∈ LinearMap.ker π := by
      intro A
      have := congrFun (lift_bd (ε := allT n) π EY E (fun i _ => hπ _ _) x') A
      rw [hπx, hc] at this
      exact this
    let y : Cn n (LinearMap.ker π) := fun A => ⟨_, hy A⟩
    have hιy : lift n (LinearMap.ker π).subtype y = bd (allT n) EY x' := rfl
    have hys : SuppIn (inU lev) y := supp_of (bd_supp lev EY hx's) fun A hA => Subtype.ext hA
    have hyd : CompanionTheory.RgExh.U.Deg j y := deg_of _ (bd_deg EY hx'd) fun A hA => Subtype.ext hA
    have hyb : bd (allT n) EK y = 0 := by
      have := lift_bd (ε := allT n) _ EK EY (fun i _ => hι _ _) y
      rw [hιy, show bd (allT n) EY (bd (allT n) EY x') = 0 from
        LinearMap.congr_fun (koszul_differential_sq_zero n (allT n) Y EY fun a b c d _ _ => hY a b c d) x'] at this
      funext A
      exact Subtype.ext (congrFun this A)
    obtain ⟨w, hws, hwd, hDw⟩ := ih _ EK hEK y hys hyd hyb
    have hpush := congrArg (lift n (LinearMap.ker π).subtype) hDw
    rw [map_sub, lift_ev _ EK EY hι, lift_evLc lev _ EK EY hι, lift_bd (ε := allT n) _ EK EY (fun i _ => hι _ _),
      hιy] at hpush
    obtain ⟨f1, f2, f3⟩ := evLc_facts hlev hY b x' hx's
    have c1 : bd (allT n) EY (lift n (ev EY a) x') = lift n (ev EY a) (bd (allT n) EY x') :=
      bd_lift_comm lev EY _ ((hab Y EY hY).1) hx's
    have hsw : SuppIn (inU lev) (lift n (LinearMap.ker π).subtype w) := supp_of hws fun A h => by simp [h]
    have hdw : CompanionTheory.RgExh.U.Deg (j + 1) (lift n (LinearMap.ker π).subtype w) := deg_of _ hwd fun A h => by simp [h]
    obtain ⟨t, ht, htd, hbt⟩ := hac j (lift n (ev EY a) x' - evLc lev EY b x' - lift n (LinearMap.ker π).subtype w)
      (supp_sub (supp_sub (supp_of hx's fun A h => by simp [h]) f1) hsw)
      (deg_sub (deg_sub (deg_of _ hx'd fun A h => by simp [h]) (f2 _ hx'd)) hdw)
      (by rw [map_sub, map_sub, c1, f3, hpush, sub_self])
    refine ⟨lift n π t, supp_of ht fun A h => by simp [h], deg_of _ htd fun A h => by simp [h], ?_⟩
    have h2 : lift n π (lift n (LinearMap.ker π).subtype w) = 0 := by
      funext A
      exact (w A).2
    rw [← lift_bd π EY E (fun i _ => hπ _ _), hbt, map_sub, map_sub, h2, lift_ev π EY E hπ, lift_evLc lev π EY E hπ,
      hπx, sub_zero]
end GlobalTheory.CompanionTheory.GenCOUP
