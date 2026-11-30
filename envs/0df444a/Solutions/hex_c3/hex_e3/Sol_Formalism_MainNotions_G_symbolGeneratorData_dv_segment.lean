-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_segment
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:23.588391+00:00
-- url     : https://prove2.me/submissions/cc8427f2-876c-4767-881c-95ff71a35628

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_ae.hex_6a.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_div_list
import Theorems.hex_61.hex_36.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_lt
import Theorems.hex_ec.hex_19.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_inj
import Theorems.hex_2a.hex_8e.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_mem
import Theorems.hex_06.hex_8d.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_surj
import Theorems.hex_66.hex_c5.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_inj
import Theorems.hex_ad.hex_10.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_mem_nonW
import Theorems.hex_76.hex_73.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_letter
import Theorems.hex_a4.hex_6d.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_frame_letter
import Theorems.hex_d7.hex_ed.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_last_nonW
import Theorems.hex_d6.hex_80.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_W_frame
import Theorems.hex_4a.hex_af.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_nonW_of
import Theorems.hex_10.hex_54.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_nonW_image
import Theorems.hex_04.hex_5b.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_plnm_det
import Theorems.hex_83.hex_9c.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_degOther_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3b.hex_7a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entries_strictMono
import Theorems.hex_21.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entry_le_last
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
variable {O : Type} [CommRing O] {K : ℕ}
variable [IsDomain O] [NeZero r] [NeZero K]
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hE : FieldMultidegreeDivisibility) (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (j : ℤ) (m1 m2 ms : ℕ)
    (hms : (F.letters j).card * m1 + m2 ≤ ms) (dd : ℤ → ℕ)
    (d' d'' : Fin (Mj F j) → ℕ) (A : MvPolynomial (Fin (Mj F j) × Fin r) O)
    (G : MvPolynomial (Fin (Mj F j) × Fin K) O) (Mx : Fin (Mj F j) → ℤ)
    (hA : A ∈ Pol O r d') (hG : G ∈ Pol O K d'') (hW : ∀ i, F.IsW j (eL F j i) → d'' i = 0)
    (hC : CondM F j (ms : ℤ) A G Mx) (hdd : ∀ a, d' a ≤ dd (eL F j a))
    (hval : ∀ i, ¬ F.IsW j (eL F j i) →
      ((((∑ y ∈ (F.letters j).filter (fun y => Even y ∧ y < eL F j i ∧ ∀ l < r, y ≠ Arow F (eL F j i) l), dd y : ℕ) : ℤ)
        + (ms : ℤ) : ℤ) : WithTop ℤ) ≤ valS (LLs F j).toLetters {y | y < i} A) :
    ∃ P' ∈ MGen0 F j O K,
      plnm F j O K (rename (plVar (K := K)) A * rename (tanVar (r := r)) G) = Dv F j O K m1 m2 * P' := by
  have hAex : ∀ (i : Fin (Mj F j)) (l : Fin r), ∃ a : Fin (Mj F j),
      ¬ F.IsW j (eL F j i) → eL F j a = Arow F (eL F j i) l.val := by
    intro i l
    by_cases h : F.IsW j (eL F j i)
    · exact ⟨i, fun h' => absurd h h'⟩
    · obtain ⟨a, ha⟩ := dv_eL_surj F j _ (dv_Arow_letter hV hn hr j (eL F j i) (dv_nonW_of j i h) l.val l.2)
      exact ⟨a, fun _ => ha⟩
  choose Ai hAi using hAex
  have hWex : ∀ l : Fin r, ∃ a, eL F j a = F.fr (j - 1) l.val :=
    fun l => dv_eL_surj F j _ (dv_frame_letter hV hr j l.val l.2)
  choose Aw hAw using hWex
  have hne : (nonW F j).Nonempty := ⟨_, dv_last_nonW hV hr j⟩
  have hx0 := (dv_mem_nonW j _).1 (Finset.min'_mem _ hne)
  obtain ⟨i0, hi0⟩ := dv_eL_surj F j ((nonW F j).min' hne) hx0.1
  have hi0W : ¬ F.IsW j (eL F j i0) := by
    rw [hi0]; unfold Frames.IsW; exact not_le.2 hx0.2
  set I := univ.filter fun i : Fin (Mj F j) => ¬ F.IsW j (eL F j i) with hI
  set tasks : List (Set (Fin (Mj F j)) × (Fin r → Fin (Mj F j)) × ℕ) :=
    (I.toList.map fun i => (({y | y < i} : Set (Fin (Mj F j))), Ai i, m1)) ++ [({y | y < i0}, Aw, m2)] with htasks
  have hsum : (tasks.map fun t => t.2.2).sum = I.card * m1 + m2 := by
    rw [htasks, List.map_append, List.sum_append, List.map_map]
    simp [Function.comp_def]
  have hIc : I.card ≤ (F.letters j).card := by
    have := Finset.card_le_univ I
    simpa using this
  have htot : (tasks.map fun t => t.2.2).sum ≤ ms := by
    rw [hsum]
    have := Nat.mul_le_mul_right m1 hIc
    omega
  have hprod : (tasks.map fun t => letterDeterminant O t.2.1 ^ t.2.2).prod =
      (∏ i ∈ I, letterDeterminant O (Ai i) ^ m1) * letterDeterminant O Aw ^ m2 := by
    rw [htasks, List.map_append, List.prod_append, List.map_map, ← Finset.prod_map_toList]
    simp [Function.comp_def]
  have hvalid : ∀ t ∈ tasks, Function.Injective t.2.1 ∧
      ∀ l, t.2.1 l ∈ t.1 ∧ (LLs F j).toLetters.vec (t.2.1 l) = true := by
    intro t ht
    rw [htasks, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      have hiW : ¬ F.IsW j (eL F j i) := (Finset.mem_filter.1 (Finset.mem_toList.1 hi)).2
      refine ⟨?_, fun l => ⟨?_, ?_⟩⟩
      · intro l l' hll
        have h1 : Arow F (eL F j i) l.val = Arow F (eL F j i) l'.val := by
          rw [← hAi i l hiW, ← hAi i l' hiW]; exact congrArg _ hll
        exact Fin.ext (dv_Arow_inj hV hn hr _ _ _ l.2 l'.2 h1)
      · show Ai i l < i
        rw [← dv_eL_lt F j, hAi i l hiW]
        exact (window_holds_even_tops n' r F L₁ N₁ hV hn hr _ l.val l.2).2.2
      · show decide (Even (eL F j (Ai i l))) = true
        rw [hAi i l hiW]
        exact decide_eq_true (window_holds_even_tops n' r F L₁ N₁ hV hn hr _ l.val l.2).1
    · rw [List.mem_singleton] at ht
      subst ht
      refine ⟨?_, fun l => ⟨?_, ?_⟩⟩
      · intro l l' hll
        have h1 : F.fr (j - 1) l.val = F.fr (j - 1) l'.val := by
          rw [← hAw l, ← hAw l']; exact congrArg _ hll
        rcases lt_trichotomy l.val l'.val with g | g | g
        · have := frame_entries_strictMono F L₁ N₁ hV (j - 1) l.val l'.val g l'.2; omega
        · exact Fin.ext g
        · have := frame_entries_strictMono F L₁ N₁ hV (j - 1) l'.val l.val g l.2; omega
      · show Aw l < i0
        rw [← dv_eL_lt F j, hAw l, hi0]
        have := frame_entry_le_last F L₁ N₁ hV (j - 1) l.val l.2
        omega
      · show decide (Even (eL F j (Aw l))) = true
        rw [hAw l]
        exact decide_eq_true (hV.2.2.2.2.1 (j - 1) l.val l.2).2
  have hvals : ∀ t ∈ tasks, (((otherVectorDegree (LLs F j).toLetters t.1 t.2.1 d' : ℤ) +
      (((tasks.map fun t => t.2.2).sum : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ valS (LLs F j).toLetters t.1 A := by
    intro t ht
    rw [htasks, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      have hiW : ¬ F.IsW j (eL F j i) := (Finset.mem_filter.1 (Finset.mem_toList.1 hi)).2
      have h1 := dv_degOther_le j i (Ai i) (fun l => hAi i l hiW) d' dd hdd
      refine le_trans (WithTop.coe_le_coe.2 ?_) (hval i hiW)
      show (otherVectorDegree (LLs F j).toLetters {y | y < i} (Ai i) d' : ℤ) + _ ≤ _
      omega
    · rw [List.mem_singleton] at ht
      subst ht
      have h0 : otherVectorDegree (LLs F j).toLetters {y | y < i0} Aw d' = 0 := by
        unfold otherVectorDegree
        apply Finset.sum_eq_zero
        intro a _
        rw [if_neg]
        rintro ⟨h1, _, h3⟩
        apply h3
        have h4 : eL F j a < (nonW F j).min' hne := by rw [← hi0]; exact (dv_eL_lt F j a i0).2 h1
        have h5 : eL F j a ≤ F.fr (j - 1) (r - 1) := by
          by_contra hc
          have h6 : eL F j a ∈ nonW F j := (dv_mem_nonW j _).2 ⟨dv_eL_mem F j a, not_le.1 hc⟩
          have := Finset.min'_le _ _ h6
          omega
        obtain ⟨l, hl, he⟩ := dv_W_frame hV hr j _ (dv_eL_mem F j a) h5
        exact ⟨⟨l, hl⟩, dv_eL_inj F j (by rw [hAw ⟨l, hl⟩]; exact he.symm)⟩
      refine le_trans (WithTop.coe_le_coe.2 ?_) (hval i0 hi0W)
      show (otherVectorDegree (LLs F j).toLetters {y | y < i0} Aw d' : ℤ) + _ ≤ _
      rw [h0]
      have : (0 : ℤ) ≤ ((∑ y ∈ (F.letters j).filter
        (fun y => Even y ∧ y < eL F j i0 ∧ ∀ l < r, y ≠ Arow F (eL F j i0) l), dd y : ℕ) : ℤ) := Int.natCast_nonneg _
      omega
  obtain ⟨d1, A', hA', hAe, hval2⟩ := dv_div_list hE (LLs F j).toLetters tasks hvalid d' A hA hvals
  have hC' : CondM F j 0 A' G Mx := by
    intro i hiW
    obtain ⟨h1, h2⟩ := hC i hiW
    refine ⟨fun he => ⟨(h1 he).1, ?_⟩, fun he => ⟨(h2 he).1, ?_⟩⟩
    · exact le_trans (WithTop.coe_le_coe.2 (by omega)) (hval2 _ _ (h1 he).2)
    · exact le_trans (WithTop.coe_le_coe.2 (by omega)) (hval2 _ _ (h2 he).2)
  refine ⟨plnm F j O K (rename (plVar (K := K)) A' * rename (tanVar (r := r)) G),
    ⟨d1, d'', A', G, Mx, hA', hG, hW, hC', rfl⟩, ?_⟩
  have hDv : plnm F j O K (rename (plVar (K := K)) ((∏ i ∈ I, letterDeterminant O (Ai i) ^ m1) * letterDeterminant O Aw ^ m2)) =
      Dv F j O K m1 m2 := by
    unfold Dv
    rw [map_mul, map_mul, map_prod, map_prod, map_pow, map_pow, dv_plnm_det, dv_nonW_image,
      Finset.prod_image (fun a _ b _ h => dv_eL_inj F j h)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      have hiW : ¬ F.IsW j (eL F j i) := (Finset.mem_filter.1 hi).2
      rw [map_pow, map_pow, dv_plnm_det]
      unfold Dseg
      simp only [hAi i _ hiW]
    · unfold Wseg
      simp only [hAw]
  conv_lhs => rw [hAe, hprod]
  rw [map_mul (rename (plVar (K := K))), mul_assoc, map_mul (plnm F j O K), hDv]
end Formalism.MainNotions.G.symbolGeneratorData
