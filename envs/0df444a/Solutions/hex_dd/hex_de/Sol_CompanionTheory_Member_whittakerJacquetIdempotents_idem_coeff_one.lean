-- Prove2me | solution 1 for CompanionTheory.Member.whittakerJacquetIdempotents_idem_coeff_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:43:34.224434+00:00
-- url     : https://prove2.me/submissions/7404f076-8f96-4e51-ae74-cdb57b61dc6b

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField
import Theorems.hex_d3.hex_41.Thm_CompanionTheory_Member_UnipotentColumnData_entN_mul
import Theorems.hex_77.hex_15.Thm_CompanionTheory_Member_UnipotentColumnData_uni_mul
import Theorems.hex_be.hex_0b.Thm_CompanionTheory_Member_UnipotentColumnData_uni_one
import Theorems.hex_d4.hex_48.Thm_CompanionTheory_Member_UnipotentColumnData_entN_one
import Theorems.hex_d7.hex_52.Thm_CompanionTheory_Member_UnipotentColumnData_eDat_idem
import Theorems.hex_d9.hex_71.Thm_CompanionTheory_Member_UnipotentColumnData_card_uni
import Theorems.hex_09.hex_29.Thm_CompanionTheory_Member_UnipotentColumnData_card_lt
import Theorems.hex_5d.hex_54.Thm_CompanionTheory_Member_UnipotentColumnData_sup_mul
import Theorems.hex_59.hex_b1.Thm_CompanionTheory_Member_UnipotentColumnData_eDat_col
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory.Member.UnipotentColumnData
namespace CompanionTheory.Member
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N k s : ℕ) (ψ : AddChar (ZMod g) ℂ), eU g N ψ * eU g N ψ = eU g N ψ ∧ (eU g N ψ).coeff 1 = ((g : ℂ) ^ (N * (N - 1) / 2))⁻¹ ∧ (N = k + 2 * s + 1 → eJ g N k s ψ * eJ g N k s ψ = eJ g N k s ψ ∧ (eJ g N k s ψ).coeff 1 = (g : ℂ) ^ k * ((g : ℂ) ^ (N * (N - 1) / 2))⁻¹) ∧ (k < N → eJ' g N k ψ * eJ' g N k ψ = eJ' g N k ψ ∧ (eJ' g N k ψ).coeff 1 = (g : ℂ) ^ k * ((g : ℂ) ^ (N * (N - 1) / 2))⁻¹) := by
  intro g _ N k s ψ
  have hP : ∀ M : Mt g N, IsUniUp M ↔
      IsUniUp M ∧ ∀ p : Fin N × Fin N, p.1 < p.2 → False → M p.1 p.2 = 0 :=
    fun M => ⟨fun h => ⟨h, fun _ _ hf => hf.elim⟩, fun h => h.1⟩
  have hcard := card_uni (fun _ => False) IsUniUp hP
  obtain ⟨e1, e2⟩ := eDat_idem (g := g) (N := N) IsUniUp
    (fun M => ∑ i ∈ Finset.range (N - 1), entN M i (i + 1)) ψ uni_one
    (fun M M' hM hM' => uni_mul M M' hM hM')
    (fun M M' hM hM' => sup_mul (N - 1) (fun i => i) (fun i => i + 1) (fun _ => rfl) M M' hM hM')
  refine ⟨e1, e2.trans ?_, ?_, ?_⟩
  · rw [hcard]
    simp only [not_false_eq_true, and_true, card_lt, Nat.cast_pow]
  · intro hN
    have hc : s + k < N := by omega
    unfold eJ
    refine eDat_col (g := g) s k hc _ (phiJ k s) ψ (fun M => Iff.rfl)
      ⟨uni_one, fun a _ ha => entN_one a (s + k) ha⟩ ?_ ?_
    · intro M M' hM hM'
      refine ⟨uni_mul M M' hM.1 hM'.1, fun a ha1 ha2 => ?_⟩
      rw [entN_mul M M' hM.1 hM'.1 a (s + k) ha2 (fun b hb1 hb2 => hM'.2 b (by omega) hb2),
        hM.2 a ha1 ha2, hM'.2 a ha1 ha2, add_zero]
    · intro M M' hM hM'
      have e1 : ∑ i ∈ Finset.range (s - 1), entN (M * M') i (i + 1) =
          ∑ i ∈ Finset.range (s - 1), entN M i (i + 1) + ∑ i ∈ Finset.range (s - 1), entN M' i (i + 1) :=
        sup_mul (s - 1) (fun i => i) (fun i => i + 1) (fun _ => rfl) M M' hM.1 hM'.1
      have e3 : ∑ i ∈ Finset.range (s - 1), entN (M * M') (s + k + 1 + i) (s + k + 2 + i) =
          ∑ i ∈ Finset.range (s - 1), entN M (s + k + 1 + i) (s + k + 2 + i) +
            ∑ i ∈ Finset.range (s - 1), entN M' (s + k + 1 + i) (s + k + 2 + i) :=
        sup_mul (s - 1) (fun i => s + k + 1 + i) (fun i => s + k + 2 + i) (fun i => by omega)
          M M' hM.1 hM'.1
      have e4 : ∑ a ∈ Finset.range (k - 1), entN (M * M') (s + a) (s + a + 1) =
          ∑ a ∈ Finset.range (k - 1), entN M (s + a) (s + a + 1) +
            ∑ a ∈ Finset.range (k - 1), entN M' (s + a) (s + a + 1) :=
        sup_mul (k - 1) (fun a => s + a) (fun a => s + a + 1) (fun _ => rfl) M M' hM.1 hM'.1
      unfold phiJ
      rw [e1, e3, e4]
      split_ifs with hs
      · rw [entN_mul M M' hM.1 hM'.1 (s - 1) (s + k) (by omega)
            (fun b hb1 hb2 => hM'.2 b (by omega) hb2),
          entN_mul M M' hM.1 hM'.1 (s + k) (s + k + 1) (by omega) (fun b hb1 hb2 => by omega)]
        ring
      · ring
  · intro hk
    unfold eJ'
    refine eDat_col (g := g) 0 k (by omega) _ _ ψ ?_
      ⟨uni_one, fun a ha => entN_one a k ha⟩ ?_
      (fun M M' hM hM' => sup_mul (N - 1) (fun i => i) (fun i => i + 1) (fun _ => rfl) M M' hM.1 hM'.1)
    · intro M
      simp only [zero_le, true_implies, zero_add]
    · intro M M' hM hM'
      refine ⟨uni_mul M M' hM.1 hM'.1, fun a ha => ?_⟩
      rw [entN_mul M M' hM.1 hM'.1 a k ha (fun b _ hb2 => hM'.2 b hb2), hM.2 a ha, hM'.2 a ha, add_zero]
end CompanionTheory.Member
