-- Prove2me | solution 1 for GlobalTheory.RowIndex.local_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:14.224521+00:00
-- url     : https://prove2.me/submissions/83ab698f-3e32-4eca-8726-c0e66814a7b6

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_6d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedDegreeOneOfNcardPlacesOver
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_35.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioProd
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Theorems.hex_d4.hex_84.Thm_GlobalTheory_RowIndex_mem_span_supp
import Theorems.hex_40.hex_57.Thm_GlobalTheory_RowIndex_isRowLev_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG MeasureTheory
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution {N p k s : ℕ} (hN : N = s + k + 1 + s) {R L : Type} [CommRing R] [AddCommGroup L] [Module R L]
    {r r' : R →+* ZMod p} (c : L →ₛₗ[r] (Fin N → ZMod p)) (c' : L →ₛₗ[r'] (Fin N → ZMod p)) (b b' : Fin N → L)
    (hb : ∀ j, c (b j) = Pi.single j 1) (hb' : ∀ j, c' (b' j) = Pi.single j 1)
    (h1 : ∀ j : Fin N, j.1 < s → b j = b' j.rev) (h2 : ∀ j : Fin N, j.1 = s + k → b j = - b' j)
    (ε : R) (hε : r' ε = 0) (h3 : ∀ j : Fin N, s ≤ j.1 → j.1 < s + k → ε • b j = b j)
    (T : L →ₗ[R] L) (M : GL (Fin N) (ZMod p))
    (hM : ∀ i j, c (T (b j)) i = M.1 i j ∧ c' (T (b' j)) i = (M⁻¹).1 j i) :
    ((∀ j : Fin N, j.1 < s + k →
        c (T (b j) - b j) ∈ Submodule.span (ZMod p) (c '' (b '' {i | i < j})) ∧
        c' (T (b j) - b j) ∈ Submodule.span (ZMod p) (c' '' (b '' {i | i < j}))) ∧
      ∀ j : Fin N, j.1 = s + k →
        c (T (b j) - b j) ∈ Submodule.span (ZMod p) (c '' (b '' {i | i.1 < s})) ∧
        c' (T (b j) - b j) ∈ Submodule.span (ZMod p) (c' '' (b '' {i | i.1 < s}))) ↔
      Formalism.MainNotions.StandardLattice.IsRowLev k s M.1 := by
  have hMi : (M⁻¹).1 * M.1 = 1 := M.inv_mul
  have hMi' : M.1 * (M⁻¹).1 = 1 := M.mul_inv
  rw [isRowLev_iff M.1 (M⁻¹).1 hMi hMi']
  have hA : ∀ j i, c (T (b j) - b j) i = (M.1 - 1) i j := by
    intro j i
    rw [map_sub, Pi.sub_apply, (hM i j).1, hb, Matrix.sub_apply, Pi.single_apply, Matrix.one_apply]
  have hB : ∀ m l, c' (T (b' m) - b' m) l = ((M⁻¹).1 - 1) m l := by
    intro m l
    rw [map_sub, Pi.sub_apply, (hM l m).2, hb', Matrix.sub_apply, Pi.single_apply, Matrix.one_apply]
    by_cases e : l = m
    · subst e; simp
    · simp [e, Ne.symm e]
  have hz : ∀ j : Fin N, s ≤ j.1 → j.1 < s + k → c' (T (b j) - b j) = 0 := by
    intro j hj1 hj2
    rw [← h3 j hj1 hj2, map_smul, ← smul_sub, map_smulₛₗ, hε, zero_smul]
  have spanC : ∀ (P : Fin N → Prop) (v : Fin N → ZMod p),
      v ∈ Submodule.span (ZMod p) (c '' (b '' {i | P i})) ↔ ∀ i, ¬ P i → v i = 0 := by
    intro P v
    refine mem_span_supp _ P ?_ ?_ v
    · rintro u ⟨_, ⟨i0, hi0, rfl⟩, rfl⟩ i hi
      rw [hb, Pi.single_apply, if_neg]
      rintro rfl
      exact hi hi0
    · intro i hi
      exact ⟨b i, ⟨i, hi, rfl⟩, hb i⟩
  have spanC' : ∀ (P : Fin N → Prop) (v : Fin N → ZMod p), (∀ i, P i → i.1 < s) →
      (v ∈ Submodule.span (ZMod p) (c' '' (b '' {i | P i})) ↔ ∀ l : Fin N, ¬ P l.rev → v l = 0) := by
    intro P v hP
    refine mem_span_supp _ (fun l => P l.rev) ?_ ?_ v
    · rintro u ⟨_, ⟨i0, hi0, rfl⟩, rfl⟩ l hl
      rw [h1 i0 (hP i0 hi0), hb', Pi.single_apply, if_neg]
      intro e
      apply hl
      show P l.rev
      rw [e, Fin.rev_rev]
      exact hi0
    · intro l hl
      refine ⟨b l.rev, ⟨l.rev, hl, rfl⟩, ?_⟩
      rw [h1 _ (hP _ hl), hb', Fin.rev_rev]
  constructor
  · rintro ⟨hP, hQ⟩
    refine ⟨fun j hj i hi => ?_, fun j hj i hi => ?_, fun i hi l hl => ?_⟩
    · rw [← hA]
      exact (spanC (· < j) _).1 (hP j hj).1 i hi
    · rw [← hA]
      exact (spanC (fun i => i.1 < s) _).1 (hQ j hj).1 i hi
    · have hl' : l.1 ≤ i.1 := not_lt.1 hl
      have hlr := Fin.val_rev l
      have hir := Fin.val_rev i
      have hi2 := i.2
      have hl2 := l.2
      by_cases hi' : i.1 = s + k
      · have e : T (b i) - b i = -(T (b' i) - b' i) := by
          rw [h2 i hi', map_neg]
          abel
        have h5 := (hQ i hi').2
        rw [e, map_neg, Submodule.neg_mem_iff] at h5
        rw [← hB]
        refine (spanC' (fun i => i.1 < s) _ (fun _ h => h)).1 h5 l ?_
        show ¬ l.rev.1 < s
        omega
      · have hj : i.rev.1 < s := by omega
        have h5 := (hP i.rev (by omega)).2
        have e : T (b i.rev) - b i.rev = T (b' i) - b' i := by
          rw [h1 _ hj, Fin.rev_rev]
        rw [e] at h5
        rw [← hB]
        refine (spanC' (· < i.rev) _ (fun _ h => lt_trans (show _ < i.rev.1 from h) hj)).1 h5 l ?_
        show ¬ l.rev.1 < i.rev.1
        omega
  · rintro ⟨r1, r2, r3⟩
    refine ⟨fun j hj => ⟨?_, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
    · exact (spanC (· < j) _).2 fun i hi => by rw [hA]; exact r1 j hj i hi
    · by_cases hjs : j.1 < s
      · have e : T (b j) - b j = T (b' j.rev) - b' j.rev := by rw [h1 j hjs]
        rw [e]
        refine (spanC' (· < j) _ (fun _ h => lt_trans (show _ < j.1 from h) hjs)).2 fun l hl => ?_
        rw [hB]
        have hjr := Fin.val_rev j
        have hlr := Fin.val_rev l
        have hj2 := j.2
        have hl2 := l.2
        refine r3 j.rev (by omega) l ?_
        intro hlt
        apply hl
        show l.rev.1 < j.1
        have h6 : j.rev.1 < l.1 := hlt
        omega
      · rw [hz j (not_lt.1 hjs) hj]
        exact zero_mem _
    · exact (spanC (fun i => i.1 < s) _).2 fun i hi => by rw [hA]; exact r2 j hj i hi
    · have e : T (b j) - b j = -(T (b' j) - b' j) := by
        rw [h2 j hj, map_neg]
        abel
      rw [e, map_neg, Submodule.neg_mem_iff]
      refine (spanC' (fun i => i.1 < s) _ (fun _ h => h)).2 fun l hl => ?_
      rw [hB]
      refine r3 j (le_of_eq hj.symm) l ?_
      intro hlt
      apply hl
      show l.rev.1 < s
      have hlr := Fin.val_rev l
      have hl2 := l.2
      have h6 : j.1 < l.1 := hlt
      omega
end GlobalTheory.RowIndex
