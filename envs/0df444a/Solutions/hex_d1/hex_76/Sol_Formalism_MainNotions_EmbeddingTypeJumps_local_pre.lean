-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypeJumps.local_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:23:59.675008+00:00
-- url     : https://prove2.me/submissions/c13e17c5-7b31-44ca-95e2-5877d7fb066a

import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
import Theorems.hex_63.hex_8e.Thm_Formalism_MainNotions_EmbeddingTypeJumps_sqrt_mem_Kur
import Theorems.hex_27.hex_85.Thm_Formalism_MainNotions_EmbeddingTypeJumps_sqrt_mem_Ks
import Theorems.hex_2e.hex_7c.Thm_Formalism_MainNotions_EmbeddingTypeJumps_theta_mem_Kur
import Theorems.hex_bc.hex_25.Thm_Formalism_MainNotions_EmbeddingTypeJumps_image_le
import Theorems.hex_3f.hex_5b.Thm_Formalism_BasicNotions_Host_hypOdd
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4d.hex_5f.Thm_Formalism_HC_HostRaw_d_not_dvd_QS
import Theorems.hex_d3.hex_f3.Thm_Formalism_HC_HostRaw_q_not_dvd_QS
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_f3.hex_de.Thm_Formalism_ZetaNonvanishing_EisensteinCokernelLengthsFacts_FactorialValuationBoundsFacts_key
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypeJumps
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
variable (D : D7)
open Formalism.BasicNotions.Loc Polynomial UpperTheory.InertGen
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)
namespace Formalism.MainNotions.EmbeddingTypeJumps
theorem _root_.solution (hl : l = H.q ∨ l = H.d) (Kw : FinExt l) (hE : ∀ x : H.E, J x ∈ Kw.1)
    (hdense : (Kw.1 : Set (Om l)) ⊆ closure (Set.range J)) :
    (∃ y : Om l, y ^ 2 = -(l : Om l) ∧
      Kw.1 = K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y}) ∧ Kw.1 ≤ Ks Kw 1 := by
  have hh := H.hyp
  have hqd := H.hypOdd
  have ha : (J (H.sqq)) ^ 2 = -(H.q : Om l) := by
    rw [← map_pow, H.sqq_sq]; simp
  have hb : (J (H.sqd)) ^ 2 = -(H.d : Om l) := by
    rw [← map_pow, H.sqd_sq]; simp
  have hlS : ¬ l ∣ H.QS := by rcases hl with h | h <;> rw [h]; exacts [H.q_not_dvd_QS, H.d_not_dvd_QS]
  have hl4 : l % 4 = 3 := by
    have h1 := hh.2.2.1
    have h2 := hh.2.2.2.1
    rcases hl with h | h <;> rw [h] <;> omega
  have hθ := theta_mem_Kur H J

  have key : ∀ y z : Om l, J (thetaAt H.toHostRaw l) ∈ K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} →
      J (H.sqq) ∈ K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} →
      J (H.sqd) ∈ K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} → y ∈ Kw.1 → z = y →
      Kw.1 = K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} := by
    intro y z h1 h2 h3 hy _
    have hle : K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} ≤ Kw.1 :=
      sup_le inf_le_left (IntermediateField.adjoin_le_iff.mpr (by simpa using hy))
    have : FiniteDimensional ℚ_[l] ↥Kw.1 := Kw.2
    have hfd : FiniteDimensional ℚ_[l] ↥(K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y}) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion hle).injective
    have hcl : IsClosed ((K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} :
        IntermediateField ℚ_[l] (Om l)) : Set (Om l)) :=
      Submodule.closed_of_finiteDimensional
        (K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y}).toSubalgebra.toSubmodule
    refine le_antisymm (fun x hx => ?_) hle
    refine closure_minimal ?_ hcl (hdense hx)
    rintro _ ⟨x, rfl⟩
    exact image_le H J hlS _ h1 h2 h3 x
  have hK0 : ∀ x : H.E, J x ∈ MaximalUnramifiedExtension l → ∀ y : Om l,
      J x ∈ K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} :=
    fun x hx y => (le_sup_left : K0 Kw ≤ _) ⟨hE x, hx⟩
  have hself : ∀ y : Om l, y ∈ K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} :=
    fun y => (le_sup_right : IntermediateField.adjoin ℚ_[l] {y} ≤ _)
      (IntermediateField.mem_adjoin_simple_self _ _)
  have main : ∃ y : Om l, y ^ 2 = -(l : Om l) ∧
      Kw.1 = K0 Kw ⊔ IntermediateField.adjoin ℚ_[l] {y} := by
    rcases hl with h | h
    · refine ⟨J (H.sqq), by rw [ha]; exact congrArg (fun n : ℕ => -(n : Om l)) h.symm, key _ _ (hK0 _ hθ _) (hself _) (hK0 _ ?_ _) (hE _) rfl⟩
      exact sqrt_mem_Kur H.d hh.2.1 (by have := hh.2.2.2.1; omega) (by rw [h]; exact hqd.2.2.1.symm) _ hb
    · refine ⟨J (H.sqd), by rw [hb]; exact congrArg (fun n : ℕ => -(n : Om l)) h.symm, key _ _ (hK0 _ hθ _) (hK0 _ ?_ _) (hself _) (hE _) rfl⟩
      exact sqrt_mem_Kur H.q hh.1 (by have := hh.2.2.1; omega) (by rw [h]; exact hqd.2.2.1) _ ha
  refine ⟨main, ?_⟩
  obtain ⟨y, hy, hK⟩ := main
  rw [hK]
  exact sup_le le_sup_left (IntermediateField.adjoin_le_iff.mpr
    (by simpa using sqrt_mem_Ks hl4 Kw y hy))
end Formalism.MainNotions.EmbeddingTypeJumps
