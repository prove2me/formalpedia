-- Prove2me | solution 1 for GlobalTheory.PointStepCompare.exists_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:39.916265+00:00
-- url     : https://prove2.me/submissions/0681514e-c072-445f-8331-9547861ab7c7

import Mathlib
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_a8.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SpansOverField
import Definitions.hex_58.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedHermitianSpace
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesInhabited
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPosOfTensorPos
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPosHermOfPositive
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_PointStepCompare_projective_of_free
import Theorems.hex_d7.hex_77.Thm_GlobalTheory_PointStepCompare_bar_bar
import Theorems.hex_53.hex_ef.Thm_GlobalTheory_PointStepCompare_sum_pos_of_isPosHerm
import Theorems.hex_6d.hex_9e.Thm_GlobalTheory_PointStepCompare_outer_append
import Theorems.hex_47.hex_9d.Thm_GlobalTheory_PointStepCompare_pairing_append
import Theorems.hex_fe.hex_e0.Thm_GlobalTheory_PointStepCompare_bar_outer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8d.hex_44.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_isIntegralFn_evalSum
import Theorems.hex_61.hex_f7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PairingFromOuterAgreement_pairing_eq_of_outer_eq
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointStepCompare
open NumberField IsLocalRing ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.PairingFromOuterAgreement
open GlobalTheory.IndefiniteRowSideFullHecke.BalancedHermitianSpace (Bil leastExponent IsIntegralFn IsPositiveFn IsBalancedSpace evalSum)
variable (E : Type) [Field E] [NumberField E]
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
variable [IsCMField E]
variable {S : Submodule ℝ (Bil X)}
variable [Module.Free ℤ X] [Module.Finite ℤ X]
namespace GlobalTheory.PointStepCompare
theorem _root_.solution (hS : IsBalancedSpace E S) {w : 𝓞 E} (hw : w + bar E w = 1) {n : ℕ}
    {x x' : Fin n → X} (hl : IsPosHerm E (outer E x x')) :
    ∃ l : S →ₗ[ℝ] ℝ, IsIntegralFn S l ∧ IsPositiveFn S l ∧
      ∀ β : S, l β = pairing (fun a c => (β : Bil X) a c) x x' := by
  have : Module.Finite (𝓞 E) X := Module.Finite.of_restrictScalars_finite ℤ _ _
  have := projective_of_free E (X := X)
  have ho : outer E (Fin.append (fun i => w • x i) x') (Fin.append x' fun i => w • x i) =
      outer E x x' := by
    funext η η'
    have e1 : outer E (fun i => w • x i) x' η η' = w * outer E x x' η η' := by
      simp [outer, Finset.mul_sum, mul_assoc]
    have e2 : outer E (fun i => w • x i) x' η' η = w * outer E x x' η' η := by
      simp [outer, Finset.mul_sum, mul_assoc]
    rw [outer_append, ← bar_outer E (fun i => w • x i) x' η' η, e1, e2, hl.1 η η']
    have e3 : bar E (w * bar E (outer E x x' η η')) = bar E w * outer E x x' η η' := by
      conv_rhs => rw [← bar_bar E (outer E x x' η η')]
      exact map_mul (IsCMField.ringOfIntegersComplexConj E) _ _
    rw [e3, ← add_mul, hw, one_mul]
  have hv : ∀ β : S, evalSum S (fun i => w • x i) x' β =
      pairing (fun a c => (β : Bil X) a c) x x' := fun β => by
    rw [← pairing_eq_of_outer_eq E (β : Bil X) ((hS _).1 β.2).2 _ _ _ _ ho,
      pairing_append _ ((hS _).1 β.2).1]
    rfl
  refine ⟨_, GlobalTheory.IndefiniteRowSideFullHecke.BalancedHermitianSpace.isIntegralFn_evalSum S _ _, fun γ h1 h2 => ?_, hv⟩
  rw [hv, pairing]
  exact half_pos (sum_pos_of_isPosHerm E hl _ ((hS _).1 γ.2) h1 fun h => h2 (Subtype.ext h))
end GlobalTheory.PointStepCompare
