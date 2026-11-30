-- Prove2me | solution 1 for GlobalTheory.GLp.ParLabel.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:34:31.173355+00:00
-- url     : https://prove2.me/submissions/dd228693-2e72-49d6-bf5a-1e69ecd06721

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituentStatement
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
import Theorems.hex_49.hex_15.Thm_GlobalTheory_GLp_ParLabel_idem_eq_zero
import Theorems.hex_8e.hex_5f.Thm_GlobalTheory_GLp_ParLabel_mean_idem
import Theorems.hex_8e.hex_7c.Thm_GlobalTheory_GLp_ParLabel_mean_comm
import Theorems.hex_0e.hex_50.Thm_GlobalTheory_GLp_ParLabel_push_mul
import Theorems.hex_8c.hex_55.Thm_GlobalTheory_GLp_ParLabel_tr_sum
import Theorems.hex_3f.hex_58.Thm_GlobalTheory_GLp_ParLabel_tr_single
import Theorems.hex_e9.hex_d8.Thm_GlobalTheory_GLp_ParLabel_coeff_zOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_ae.Thm_GlobalTheory_T_centralIdempotentOfIrrCharacter_orthogonal_central
import Theorems.hex_52.hex_dd.Thm_GlobalTheory_T_groupAlgebraTrace_idempotent_and_irreducible_degree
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
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.ParLabel
variable {G : Type} [Group G] [Fintype G]
variable {A : Type} [Group A] [Fintype A]
variable {B : Type} [Group B] [Fintype B]
namespace GlobalTheory.GLp.ParLabel
theorem _root_.solution (i : A →* G) (j : B →* G) (hc : ∀ x y, Commute (i x) (j y)) (U : Subgroup G)
    (hi : ∀ x, ∀ u ∈ U, i x * u * (i x)⁻¹ ∈ U) (hj : ∀ x, ∀ u ∈ U, j x * u * (j x)⁻¹ ∈ U)
    (α : A → ℂ) (β : B → ℂ) (ψ : G → ℂ) (hα : IsIrr α) (hβ : IsIrr β) (hψ : IsIrr ψ)
    (hne : zOf ψ * (push i (zOf α) * (push j (zOf β) * mean U)) ≠ 0) :
    ∑ p : A × B, (∑ u : U, ψ (i p.1 * j p.2 * u)) * (α p.1⁻¹ * β p.2⁻¹) ≠ 0 := by
  intro h0
  apply hne
  have c1 : Commute (push i (zOf α)) (mean U) := Commute.sum_left _ _ _ fun x _ => mean_comm U _ (hi x) _
  have c2 : Commute (push j (zOf β)) (mean U) := Commute.sum_left _ _ _ fun x _ => mean_comm U _ (hj x) _
  have c3 : Commute (push i (zOf α)) (push j (zOf β)) :=
    Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => by
      unfold Commute SemiconjBy
      simp only [MonoidAlgebra.single_mul_single]
      rw [(hc x y).eq, mul_comm]
  have i1 : IsIdempotentElem (push i (zOf α)) := by
    unfold IsIdempotentElem
    rw [← push_mul, (GlobalTheory.T.centralIdempotentOfIrrCharacter_orthogonal_central A α α hα hα).1, if_pos rfl]
  have i2 : IsIdempotentElem (push j (zOf β)) := by
    unfold IsIdempotentElem
    rw [← push_mul, (GlobalTheory.T.centralIdempotentOfIrrCharacter_orthogonal_central B β β hβ hβ).1, if_pos rfl]
  have i3 : IsIdempotentElem (zOf ψ) := by
    unfold IsIdempotentElem
    rw [(GlobalTheory.T.centralIdempotentOfIrrCharacter_orthogonal_central G ψ ψ hψ hψ).1, if_pos rfl]
  have hz := (GlobalTheory.T.centralIdempotentOfIrrCharacter_orthogonal_central G ψ ψ hψ hψ).2.1
  have i4 : IsIdempotentElem (zOf ψ * (push i (zOf α) * (push j (zOf β) * mean U))) :=
    IsIdempotentElem.mul_of_commute (hz _) i3
      (IsIdempotentElem.mul_of_commute (c3.mul_right c1) i1 (IsIdempotentElem.mul_of_commute c2 i2 (mean_idem U)))
  apply idem_eq_zero _ i4
  rw [hz, (GlobalTheory.T.groupAlgebraTrace_idempotent_and_irreducible_degree G _ ψ).2.2]
  have : tr (push i (zOf α) * (push j (zOf β) * mean U)) ψ =
      (α 1 / (Fintype.card A : ℂ) * (β 1 / (Fintype.card B : ℂ)) * (Fintype.card U : ℂ)⁻¹) *
        ∑ p : A × B, (∑ u : U, ψ (i p.1 * j p.2 * u)) * (α p.1⁻¹ * β p.2⁻¹) := by
    rw [Fintype.sum_prod_type, push, Finset.sum_mul, tr_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [push, Finset.sum_mul, Finset.mul_sum, tr_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mean, Finset.mul_sum, Finset.mul_sum, tr_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [MonoidAlgebra.single_mul_single, tr_single, coeff_zOf, mul_assoc]
    ring
  rw [this, h0, mul_zero, mul_zero]
end GlobalTheory.GLp.ParLabel
