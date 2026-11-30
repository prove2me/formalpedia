-- Prove2me | solution 1 for GlobalTheory.ExportFromInputs.abHyp_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:41:45.676337+00:00
-- url     : https://prove2.me/submissions/055523db-74c7-42ad-8daf-32dcd9ad9403

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Theorems.hex_d7.hex_c0.Thm_GlobalTheory_ExportFromInputs_isLatIn_map
import Theorems.hex_89.hex_77.Thm_GlobalTheory_ExportFromInputs_isLatIn_smul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ExportFromInputs_isLatIn_of_span
import Theorems.hex_96.hex_5f.Thm_GlobalTheory_ExportFromInputs_span_of_isLatIn
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_ExportFromInputs_card_ne_zero
import Theorems.hex_9f.hex_17.Thm_GlobalTheory_ExportFromInputs_zO_eq
import Theorems.hex_e7.hex_ca.Thm_GlobalTheory_ExportFromInputs_central_of_map
import Theorems.hex_0c.hex_a2.Thm_GlobalTheory_ExportFromInputs_zO_mem
import Theorems.hex_2c.hex_06.Thm_GlobalTheory_ExportFromInputs_isLatIn_B
import Theorems.hex_31.hex_fd.Thm_GlobalTheory_ExportFromInputs_map_AO
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_49.Thm_GlobalTheory_LengthCommensurable_sup
import Theorems.hex_38.hex_ff.Thm_GlobalTheory_TwistInputsTest_act_comm
import Theorems.hex_4b.hex_5b.Thm_GlobalTheory_TwistInputsTest_goodPart_le_typeSubspace
import Theorems.hex_3a.hex_48.Thm_GlobalTheory_TwistInputsTest_mem_typeSubspace_iff_unipotent_character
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open GlobalTheory.TwistInputsTest
namespace GlobalTheory.ExportFromInputs
theorem _root_.solution (E : ExpDat Y) (i : X.Tw) (hi : X.NonzeroIndexPlace i) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.m) (b : Bool)
    (z : Bool → MonoidAlgebra (X.O i) (G0g N))
    (hz : MonoidAlgebra.map (algebraMap (X.O i) (FractionRing (X.O i))).toAddMonoidHom (z b) =
      ((D.what₂.restRowsFiniteGroupCard : ℕ) : FractionRing (X.O i)) • Y.eAlg i b)
    (S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)) (h3 : IsotypicPartsInternalDirectSum Y E) (h5 : GroupAlgebraIntegrality Y) (h11 : GoodLatticePoints Y)
    (hF : FullRk Y E i j b (SgJ Y E i j b)) (hS : BasisOf Y i j b (SgJ Y E i j b) (S j b)) :
    ABHyp Y i (fam Y i z S) j b := by
  obtain ⟨hG, hfg, hsp, hhk, ht2, -⟩ := h3 i hi j hj b
  have hcomm := ((h5 i hi b).2 j hj).1
  have hA : (fam Y i z S).A j b = AO Y i j b := zO_eq Y i j b _ hz
  have hB := isLatIn_B Y i j b hfg hsp
  have hAV : ∀ x ∈ Fm0 Y i j b, AO Y i j b x ∈ V0 Y i j b := fun x hx =>
    ((V0 Y i j b).restrictScalars (X.O i)).smul_mem _ ⟨x, hx, rfl⟩
  have hAM : (Mall Y i j b).map (AO Y i j b) ≤ Mall Y i j b ⊓ (V0 Y i j b).restrictScalars (X.O i) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨?_, goodPart_le_typeSubspace Y i j b (hAV x hx.2)⟩, hAV x hx.2⟩
    rw [← zO_eq Y i j b _ hz]
    exact zO_mem Y i j b _ hG _ x hx.1
  have he : ∀ k P, HkIdx i k P → ∀ x, eG Y i j b (Y.hkF i j b k P x) = Y.hkF i j b k P (eG Y i j b x) :=
    fun k P h x => act_comm Y i j b _ (fun g x => LinearMap.congr_fun (hcomm g k P h) x) _ x
  have hspA : Submodule.span (FractionRing (X.O i))
      (((Mall Y i j b).map (AO Y i j b) : Submodule (X.O i) (Y.Fm i j b)) : Set (Y.Fm i j b)) = V0 Y i j b := by
    rw [map_AO]
    apply span_of_isLatIn
    apply isLatIn_smul _ (card_ne_zero i)
    exact isLatIn_map (eO Y i j b) (isLatIn_of_span hfg hsp)
  unfold ABHyp
  rw [hA]
  refine ⟨hfg, hhk, hAM.trans inf_le_left, ?_, hAM, ?_, hS.2.1, ?_, central_of_map Y i b _ hz, ?_, ?_,
    h11 i hi j hj b⟩
  · show IsLatIn _ ((Submodule.span (FractionRing (X.O i))
      (((Mall Y i j b).map (AO Y i j b) : Submodule (X.O i) (Y.Fm i j b)) : Set (Y.Fm i j b))).restrictScalars _)
    rw [hspA]; exact hB
  · rintro k P h _ ⟨x, hx, rfl⟩
    refine ⟨hhk k P h ⟨x, hx.1, rfl⟩, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx.2
    refine ⟨Y.hkF i j b k P y, ?_, he k P h y⟩
    refine (mem_typeSubspace_iff_unipotent_character Y i j b _).2 fun u => ?_
    have := LinearMap.congr_fun (hcomm u k P h) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, (mem_typeSubspace_iff_unipotent_character Y i j b y).1 hy u, map_smul]
  · refine Eq.trans ?_ (span_of_isLatIn hB).symm
    rw [← hF.2.2, ← hS.2.2, Submodule.span_span_of_tower]
    rfl
  · intro k P h
    ext x
    show ((D.what₂.restRowsFiniteGroupCard : ℕ) : X.O i) • eG Y i j b (Y.hkF i j b k P x) =
      hkO Y i j b k P (((D.what₂.restRowsFiniteGroupCard : ℕ) : X.O i) • eG Y i j b x)
    rw [map_smul, he k P h]; rfl
  · have : ∀ a : Y.Dat i j b, ∃ c : ℕ, a ∈ S j b → ∀ Q M, (∀ P ∈ Q, Formalism.BasicNotions.IsSplitPl D.host P) →
        ClsQ (D := D) Q → Disjoint Q (X.S0 i) → Disjoint Q (Y.lev i j b a) →
        ((X.l i : X.O i) ^ c) • Y.thU i j b Q M a ∈ LinearMap.range ((Mall Y i j b).subtype.rTensor _) := by
      intro a
      by_cases ha : a ∈ S j b
      · obtain ⟨c, hc⟩ := ht2 a (hS.1 ha)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
    choose c hc using this
    refine ⟨(S j b).sup c, fun Q M h1 h2 h4 a ha h6 => ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := c) ha)
    show ((X.l i : X.O i) ^ (S j b).sup c) • Y.thU i j b Q M a ∈ _
    have ha' : a ∈ S j b := ha
    rw [show (S j b).sup c = d + c a by rw [add_comm]; exact hd, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (hc a ha' Q M h1 h2 h4 h6)
end GlobalTheory.ExportFromInputs
