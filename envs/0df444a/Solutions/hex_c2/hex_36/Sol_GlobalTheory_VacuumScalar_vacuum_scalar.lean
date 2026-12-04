-- Prove2me | solution 1 for GlobalTheory.VacuumScalar.vacuum_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:52.463541+00:00
-- url     : https://prove2.me/submissions/02afdcdc-4945-4b04-8ae6-82974ae2c3ec

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlacesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorConjHeisenbergMovedLatticeStatement
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeAgreeOfTrivialAtPrimeStatement
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds
import Theorems.hex_db.hex_77.Thm_GlobalTheory_VacuumScalar_scalar_formula
import Theorems.hex_a7.hex_b5.Thm_GlobalTheory_VacuumScalar_exists_trivial_inert
import Theorems.hex_4c.hex_6e.Thm_GlobalTheory_VacuumScalar_exists_solution
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_0b.hex_59.Thm_GlobalTheory_VacuumScalar_UnitAt_zpow
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_VacuumScalar_unitAt_neg_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_87.hex_39.Thm_GlobalTheory_HeckeVal_hecke_values
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_ed.hex_5c.Thm_GlobalTheory_NormSum_VacMove_exists_half_idem
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_NormSum_VacMove_sgA_sgA
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.VacuumScalar
open GlobalTheory.NormSum.VacMove
namespace GlobalTheory.VacuumScalar
theorem _root_.solution : ∀ D : D7, odd4 D := by
  intro D cc δ hc N N' hev e0 he _ W g g' L L' c hL hL' hO
  obtain ⟨ε, -, a1, a2, h3⟩ := exists_half_idem D
  have h1 : (ε + sgA D ε) * (ε + sgA D ε) = ε + sgA D ε := by
    have a3 : sgA D ε * sgA D ε = sgA D ε := by rw [← map_mul, a1]
    linear_combination a1 + a3 + 2 * a2
  have h2 : sgA D (ε + sgA D ε) = ε + sgA D ε := by rw [map_add, sgA_sgA, add_comm]
  refine ⟨fun z z' x x' hz hz' hx hx' => ?_, fun p hp lam hg hg' => ?_⟩
  · obtain ⟨y, b1, b2, b3⟩ := exists_trivial_inert h1 h2 h3 g hz hx
    obtain ⟨y', c1, c2, c3⟩ := exists_trivial_inert h1 h2 h3 g' hz' hx'
    obtain ⟨k, hk⟩ := scalar_formula hc hev he W hL hL' hO h1 h2 h3 b1 c1 b2 c2
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [hk, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, ← b3, ← c3, ← Units.val_pow_eq_pow_val,
      mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, mul_comm W.ep, mul_comm W.ep']
  · obtain ⟨y, b1, b2, b3⟩ := exists_solution a1 a2 h1 h2 g
    obtain ⟨y', c1, c2, c3⟩ := exists_solution a1 a2 h1 h2 g'
    obtain ⟨k, hk⟩ := scalar_formula hc hev he W hL hL' hO h1 h2 h3 (fun q hq hi => b2 q hq ((h3 q hq).1 hi))
      (fun q hq hi => c2 q hq ((h3 q hq).1 hi)) b1 c1
    have hu : ∀ {n : ℕ} (χ : HeckeU D n) (x : (AE D)ˣ), ZeroAt D p ((x : AE D) - 1) →
        UnitAt lam ((χ.f x : ℂˣ) : ℂ) := by
      intro n χ x hx
      obtain ⟨⟨m, -⟩, -, u⟩ := GlobalTheory.HeckeVal.hecke_values D n χ x
      exact ⟨m, u p lam ⟨1, ⟨by simp, by simp⟩, by rwa [mul_one]⟩⟩
    change UnitAt lam c
    rw [hk, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_natCast]
    exact ((unitAt_neg_one lam).zpow _).mul (((hu _ _ (c3 p hp.out hg')).zpow _).mul ((hu _ _ (b3 p hp.out hg)).zpow _))
end GlobalTheory.VacuumScalar
