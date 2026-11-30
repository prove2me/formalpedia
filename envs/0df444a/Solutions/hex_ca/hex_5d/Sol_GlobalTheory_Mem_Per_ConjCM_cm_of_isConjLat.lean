-- Prove2me | solution 1 for GlobalTheory.Mem.Per.ConjCM.cm_of_isConjLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:50.216956+00:00
-- url     : https://prove2.me/submissions/43783bc8-26d7-4f48-a669-25d991375f2e

import Mathlib
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Theorems.hex_b4.hex_e8.Thm_GlobalTheory_Mem_Per_ConjCM_transfer
import Theorems.hex_95.hex_12.Thm_GlobalTheory_Mem_Per_ConjCM_mem_baseLat
import Theorems.hex_64.hex_fd.Thm_GlobalTheory_Mem_Per_ConjCM_exists_periodPair_baseLat
import Theorems.hex_cc.hex_42.Thm_GlobalTheory_Mem_Per_ConjCM_exists_int_root
import Theorems.hex_0f.hex_e2.Thm_GlobalTheory_Mem_Per_ConjCM_root_cases
import Theorems.hex_5f.hex_22.Thm_GlobalTheory_Mem_Per_ConjCM_isHalfPt_baseLat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_GaloisDescent_exists_complex_ringEquiv_comp_eq
import Theorems.hex_84.hex_79.Thm_GlobalTheory_LatticeInvariants_g2_eq
import Theorems.hex_22.hex_98.Thm_GlobalTheory_LatticeInvariants_lattice_invariant_g3_eq
import Theorems.hex_3d.hex_6c.Thm_GlobalTheory_Mem_Per_Model_area_pos_of_isConjLat
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField GlobalTheory.Mem.Per
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Per GlobalTheory.Mem.Per.ConjCM
open GlobalTheory.ConjPoint
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.Per.ConjCM
theorem _root_.solution {LL : Type} [Field LL] [NumberField LL] {emb s : LL →+* ℂ} {Λ : AddSubgroup ℂ}
    (h : IsConjLat emb s (baseLat H) Λ) :
    (∀ z ∈ Λ, ((1 + Complex.I * (Real.sqrt H.d : ℂ)) / 2) * z ∈ Λ) ∧ ∃ t, IsHalfPt H.d Λ t := by
  obtain ⟨L, hL⟩ := exists_periodPair_baseLat H
  obtain ⟨⟨L', hL'⟩, -⟩ := Model.area_pos_of_isConjLat h
  obtain ⟨-, a, ha, ha'⟩ := h
  haveI : Countable LL := Countable.of_equiv _ (Module.finBasis ℚ LL).equivFun.toEquiv.symm
  obtain ⟨σ, hσ⟩ := GlobalTheory.GaloisDescent.exists_complex_ringEquiv_comp_eq emb s
  obtain ⟨c, hc⟩ := exists_int_root H
  set α := H.φ₀ (((c : H.K) : H.E)) with hα
  have hst : ∀ l ∈ L.lattice, α * l ∈ L.lattice := fun l hl => by
    obtain ⟨e, he, rfl⟩ := (mem_baseLat H l).1 ((hL l).2 hl)
    exact (hL _).1 ((mem_baseLat H _).2 ⟨c * e, H.ccK.mul_mem_left c he, by simp [hα]⟩)
  obtain ⟨p2, pa, pb⟩ := isHalfPt_baseLat H
  rw [hL] at p2 pa pb
  have hj : σ (1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)) =
      1728 * L'.g₂ ^ 3 / (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) := by
    unfold jLat TaylorLogMetric.discr at ha ha'
    rw [GlobalTheory.LatticeInvariants.g2_eq hL, GlobalTheory.LatticeInvariants.lattice_invariant_g3_eq hL] at ha
    rw [GlobalTheory.LatticeInvariants.g2_eq hL', GlobalTheory.LatticeInvariants.lattice_invariant_g3_eq hL'] at ha'
    rw [← ha, ← ha', hσ]
  obtain ⟨q, t, q2, qa, qb⟩ := transfer σ hj hst p2
    (by rcases root_cases hc with e | e
        · rw [e.1]; exact pa
        · rw [e.2]; exact pb)
    (by rcases root_cases hc with e | e
        · rw [e.2]; exact pb
        · rw [e.1]; exact pa)
  have hc' : (2 * σ α - 1) ^ 2 = -(H.d : ℂ) := by
    simpa [map_ofNat] using congrArg σ hc
  unfold IsHalfPt
  simp only [hL']
  rcases root_cases hc' with e | e
  · exact ⟨e.1 ▸ q, t, q2, e.1 ▸ qa, e.2 ▸ qb⟩
  · refine ⟨fun z hz => ?_, t, q2, e.1 ▸ qb, e.2 ▸ qa⟩
    rw [← e.1, sub_mul, one_mul]
    exact sub_mem hz (q z hz)
end GlobalTheory.Mem.Per.ConjCM
