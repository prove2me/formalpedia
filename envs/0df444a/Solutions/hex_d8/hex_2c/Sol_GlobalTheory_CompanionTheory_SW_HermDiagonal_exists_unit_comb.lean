-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermDiagonal.exists_unit_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:53:34.199127+00:00
-- url     : https://prove2.me/submissions/3ad9c5a8-6d85-420c-95d8-5570bbb79a25

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
import Theorems.hex_fb.hex_dd.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_isUnit_of_forall_notMem
import Theorems.hex_e3.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_exists_crt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermDiagonal
open HeckeCharacterZeroLocus.SiegelWeilU Matrix
open scoped TensorProduct
variable {B : Type} [CommRing B]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.HermDiagonal
theorem _root_.solution [Finite (MaximalSpectrum B)] (i0 : ι) (x l : ι → B)
    (h : ∑ i, l i * x i = 1) : ∃ c : ι → B, c i0 = 1 ∧ IsUnit (∑ i, c i * x i) := by
  classical
  choose C hC using fun i : ι =>
    exists_crt (B := B) fun m => if x i0 ∈ m.asIdeal then l i else 0
  refine ⟨Function.update C i0 1, by simp, isUnit_of_forall_notMem fun m hm => ?_⟩
  have hsplit : ∑ i, Function.update C i0 1 i * x i
      = x i0 + ∑ i ∈ Finset.univ.erase i0, C i * x i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [Function.update_self, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hsplit] at hm
  by_cases hx : x i0 ∈ m.asIdeal
  · have h1 : ∀ i, C i - l i ∈ m.asIdeal := fun i => by simpa [hx] using hC i m
    have h2 : ∑ i ∈ Finset.univ.erase i0, (C i - l i) * x i ∈ m.asIdeal :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (h1 i)
    have h3 : (1 : B) = (x i0 + ∑ i ∈ Finset.univ.erase i0, C i * x i) + l i0 * x i0 - x i0
        - ∑ i ∈ Finset.univ.erase i0, (C i - l i) * x i := by
      rw [← h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have : (1 : B) ∈ m.asIdeal := by
      rw [h3]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ hm (Ideal.mul_mem_left _ _ hx)) hx) h2
    exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 this)
  · have h1 : ∀ i, C i ∈ m.asIdeal := fun i => by simpa [hx] using hC i m
    have h2 : ∑ i ∈ Finset.univ.erase i0, C i * x i ∈ m.asIdeal :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (h1 i)
    exact hx ((Ideal.add_mem_iff_left _ h2).1 hm)
end GlobalTheory.CompanionTheory.SW.HermDiagonal
