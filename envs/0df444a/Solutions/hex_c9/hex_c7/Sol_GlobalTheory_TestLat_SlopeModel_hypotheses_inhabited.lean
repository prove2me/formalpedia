-- Prove2me | solution 1 for GlobalTheory.TestLat.SlopeModel.hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:34:39.500256+00:00
-- url     : https://prove2.me/submissions/b9cbb86b-6200-496e-861d-f4c730d784b8

import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField
import Theorems.hex_8d.hex_b4.Thm_GlobalTheory_TestLat_SlopeModel_sumGram_posDef
import Theorems.hex_8a.hex_78.Thm_GlobalTheory_TestLat_SlopeModel_exists_isMetric
import Theorems.hex_d9.hex_84.Thm_GlobalTheory_TestLat_SlopeModel_nonempty_idx
import Theorems.hex_55.hex_50.Thm_GlobalTheory_TestLat_SlopeModel_stdLat_selfDualE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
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
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder Kronecker MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.SlopeModel
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ} {C : Type}
namespace GlobalTheory.TestLat.SlopeModel
theorem _root_.solution (a : ℕ) (ha : 1 ≤ a) (k : ℕ) :
    letI : StarRing K4 := IsCMField.starRing K4
    ∃ (v₀ : InfinitePlace K4) (cE : K4 →+* K4) (emb : Unit → K4 →+* K4) (lam : Unit → DomWeight 2)
      (J : Matrix (Fin 2) (Fin 2) K4) (L : Fin (k + 1) → Submodule (𝓞 K4) (Fin 2 → K4)) (N : ℕ)
      (e : Fin N ≃ Fin (k + 1) × VVIdx lam),
      IsTotallyComplex K4 ∧ Formalism.DivisionValues.IsConjAt v₀ ∧ cE ≠ RingHom.id _ ∧
      (∀ (φ : K4 →+* ℂ) (x : K4), φ (cE x) = starRingEnd ℂ (φ x)) ∧
      (∀ τ x, star (emb τ x) = emb τ (cE x)) ∧ (1 : ℝ) ≤ a ∧ SpreadLe lam a ∧ (lam ()).w 0 - (lam ()).w 1 = a ∧
      (∀ φ : K4 →+* ℂ, (J.map φ).PosDef) ∧ (∀ c, IsSelfDualE cE J (L c)) ∧ 0 < N ∧
      (∃ X, IsMetric ((sumGram lam e (gramK emb J))⁻¹)ᵀ X) ∧ (∃ X, IsMetric (sumGram lam e (gramK emb J)) X) ∧
      (∃ X, IsMetric ((sumGram lam e (gramKd emb J))⁻¹)ᵀ X) ∧ (∃ X, IsMetric (sumGram lam e (gramKd emb J)) X) := by
  letI : StarRing K4 := IsCMField.starRing K4
  have hone : ∀ φ : K4 →+* ℂ, ((1 : Matrix (Fin 2) (Fin 2) K4).map φ).PosDef := fun φ => by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.PosDef.one
  let lam : Unit → DomWeight 2 := fun _ => wt a
  let e := (Fintype.equivFin (Fin (k + 1) × VVIdx lam)).symm
  have g1 : gramK (fun _ : Unit => RingHom.id K4) (1 : Matrix (Fin 2) (Fin 2) K4) = fun _ => 1 := by
    funext τ; simp [gramK]
  have g2 : gramKd (fun _ : Unit => RingHom.id K4) (1 : Matrix (Fin 2) (Fin 2) K4) = fun _ => 1 := by
    funext τ; simp [gramKd]
  have hm := exists_isMetric (sumGram lam e fun _ => (1 : Matrix (Fin 2) (Fin 2) K4))
    fun φ => sumGram_posDef lam e _ φ fun _ => hone φ
  haveI := nonempty_idx lam
  refine ⟨Classical.arbitrary _, (IsCMField.complexConj K4 : K4 →+* K4), fun _ => RingHom.id _, lam, 1,
    fun _ => stdLat K4 2, _, e, inferInstance, fun x => IsCMField.complexEmbedding_complexConj K4 _ x, ?_,
    fun φ x => IsCMField.complexEmbedding_complexConj K4 φ x, fun _ _ => rfl, by exact_mod_cast ha, ?_, ?_, hone,
    fun _ => stdLat_selfDualE _ 2, Fintype.card_pos, ?_, ?_, ?_, ?_⟩
  · intro h
    apply IsCMField.complexConj_ne_one K4
    ext x
    exact congrArg (fun f : K4 →+* K4 => f x) h
  · intro τ i j
    fin_cases i <;> fin_cases j <;> simp [lam, wt]
  · simp [lam, wt]
  · rw [g1]; exact hm.2
  · rw [g1]; exact hm.1
  · rw [g2]; exact hm.2
  · rw [g2]; exact hm.1
end GlobalTheory.TestLat.SlopeModel
