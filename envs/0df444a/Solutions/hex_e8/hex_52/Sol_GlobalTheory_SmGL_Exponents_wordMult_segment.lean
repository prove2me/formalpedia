-- Prove2me | solution 1 for GlobalTheory.SmGL.Exponents.wordMult_segment
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:50:27.9399+00:00
-- url     : https://prove2.me/submissions/ced2bae2-e091-4d3d-9824-ab9e1154ad3a

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_ba.hex_97.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RadfordShufflePolynomialHolds
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjectiveStatement
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInductionStatement
import Definitions.hex_71.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOneStatement
import Definitions.hex_97.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicInductionDetCharactersRankOneEquivStatement
import Definitions.hex_64.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTensorEquivLeviCharacterStatement
import Definitions.hex_68.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfSStatement
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CountBindWordShuffleByPositionsStatement
import Definitions.hex_98.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonBorelJacquetOfCuspidalSegmentJacquetStatement
import Definitions.hex_eb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUnStatement
import Definitions.hex_cb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnramifiedExponentOfIwahoriFixedVectorStatement
import Definitions.hex_2d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedCharSumsStrictConeVanishEachStatement
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClassesStatement
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetWordMultiplicityAdditiveJordanHolderStatement
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityLeviCharGeometricLemmaCeStatement
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Theorems.hex_06.hex_d6.Thm_GlobalTheory_SmGL_Exponents_wordMult_detRep
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_08.hex_7e.Thm_GlobalTheory_SmGL_Exponents_wordMult_congr
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_SmGL_IrrRep_nonempty_equiv_rep
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_e6.hex_a2.Thm_GlobalTheory_SmGL_eq_unrChar
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_SmGL_isUnram_unrChar
import Theorems.hex_27.hex_b6.Thm_GlobalTheory_SmGL_unrChar_uniformizer
import Theorems.hex_9c.hex_ad.Thm_GlobalTheory_T_exists_equiv_detCharacter_of_irreducible_rank_le_one
import Theorems.hex_48.hex_74.Thm_GlobalTheory_T_subsingleton_borelJacquet_of_cuspidal_segment_jacquet
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Exponents
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SmGL.Exponents
theorem _root_.solution {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k)
    {Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)} (hZ : IsSegmentClass k Z)
    [DecidableEq ℂˣ] (Δ : Segment k) :
    (∃ (z : ℂˣ) (l : ℕ) (hl : 0 < l),
      Δ = Segment.ofChar (unrChar k z) (isSmoothChar_of_isUnram (isUnram_unrChar k z)) l hl ∧
      ∀ w, wordMult (Z Δ).rep.ρ w =
        (({segWord (absPow k 1 ϖ) z l} : Multiset (List ℂˣ)).count w : ℕ∞)) ∨
    ∀ w, wordMult (Z Δ).rep.ρ w = 0 := by
  obtain ⟨d, hd, _, ⟨σ, rfl, hσ⟩, l, hl⟩ := Δ
  rcases (show 1 < d ∨ d = 1 by omega) with h1 | rfl
  · refine Or.inr fun w => ?_
    have := T.subsingleton_borelJacquet_of_cuspidal_segment_jacquet k l d hl h1 _ _ σ.ρ (Z ⟨d, hd, _, ⟨σ, rfl, hσ⟩, l, hl⟩).rep.ρ hσ fun e =>
      (hZ ⟨d, hd, _, ⟨σ, rfl, hσ⟩, l, hl⟩ σ rfl e _).2.1 (IrrCl.cl_rep _)
    unfold wordMult
    split_ifs
    · exact jhMult_of_subsingleton (isIrreducible_ofChar _) _
    · rfl
  obtain ⟨χ, hχ, ⟨φ⟩⟩ := T.exists_equiv_detCharacter_of_irreducible_rank_le_one k (Fin 1) _ σ.ρ σ.smooth σ.irr
  have e : (⟨1, hd, _, ⟨σ, rfl, hσ⟩, l, hl⟩ : Segment k) = Segment.ofChar χ hχ l hl := by
    have : σ.cl = (IrrRep.det (Fin 1) χ hχ).cl := IrrRep.cl_eq_iff.2 ⟨φ⟩
    unfold Segment.ofChar
    congr 1
  rw [e]
  have key : ∀ w, wordMult (Z (Segment.ofChar χ hχ l hl)).rep.ρ w =
      open Classical in if w.length = l ∧ ∀ i < l, unrChar k (w.getD i 1) = χ * absPow k (i : ℂ)
        then 1 else 0 := fun w => by
    rw [hZ.ofChar hχ hl]
    refine (wordMult_congr (IrrRep.nonempty_equiv_rep _).some w).trans
      ((wordMult_detRep (l * 1) _ w).trans ?_)
    have : ∀ i : ℕ, χ * absPow k (((l : ℂ) - 1) / 2) * absPow k ((i : ℂ) - ((l : ℂ) - 1) / 2) =
        χ * absPow k (i : ℂ) := fun i => by
      rw [mul_assoc, ← absPow_add]; congr 2; ring
    refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ rfl rfl
    rw [mul_one]
    simp only [this]
  by_cases hu : IsUnram χ
  swap
  · refine Or.inr fun w => (key w).trans (if_neg fun h => hu ?_)
    have := h.2 0 hl
    rw [Nat.cast_zero, absPow_zero, mul_one] at this
    exact this ▸ isUnram_unrChar k _
  refine Or.inl ⟨χ ϖ, l, hl, by congr 1; exact eq_unrChar hu hϖ, fun w => (key w).trans ?_⟩
  have hp : ∀ i : ℕ, χ * absPow k (i : ℂ) = unrChar k (χ ϖ * absPow k 1 ϖ ^ i) := fun i => by
    have h1 : IsUnram (χ * absPow k (i : ℂ)) := fun x hx => by
      rw [MonoidHom.mul_apply, hu x hx, isUnram_absPow k _ x hx, one_mul]
    rw [eq_unrChar h1 hϖ, MonoidHom.mul_apply]
    congr 2
    ext
    simp [val_absPow]
  have hi : ∀ a b : ℂˣ, unrChar k a = unrChar k b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← unrChar_uniformizer k a hϖ, h, unrChar_uniformizer k b hϖ], congrArg _⟩
  simp only [hp, hi, Multiset.count_singleton]
  have : (w.length = l ∧ ∀ i < l, w.getD i 1 = χ ϖ * absPow k 1 ϖ ^ i) ↔
      w = segWord (absPow k 1 ϖ) (χ ϖ) l := by
    constructor
    · rintro ⟨rfl, h⟩
      refine List.ext_getElem (by simp [segWord]) fun i h1 h2 => ?_
      have := h i h1
      rw [List.getD_eq_getElem _ _ h1] at this
      simp [segWord, this]
    · rintro rfl
      exact ⟨by simp [segWord], fun i hi => by simp [segWord, hi]⟩
  by_cases h : w = segWord (absPow k 1 ϖ) (χ ϖ) l
  · rw [if_pos (this.2 h), if_pos h, Nat.cast_one]
  · rw [if_neg fun h' => h (this.1 h'), if_neg h, Nat.cast_zero]
end GlobalTheory.SmGL.Exponents
