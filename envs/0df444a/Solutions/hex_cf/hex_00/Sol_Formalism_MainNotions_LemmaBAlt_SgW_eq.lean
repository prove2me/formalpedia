-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.SgW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:49.819374+00:00
-- url     : https://prove2.me/submissions/3f307806-23c6-4475-a956-603c4046f889

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
import Theorems.hex_34.hex_6e.Thm_Formalism_MainNotions_LemmaBAlt_wedge_split_tan
import Theorems.hex_f5.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_contr_split_tan
import Theorems.hex_11.hex_3c.Thm_Formalism_MainNotions_LemmaBAlt_wedge_split_pl
import Theorems.hex_90.hex_55.Thm_Formalism_MainNotions_LemmaBAlt_contr_split_pl
import Theorems.hex_69.hex_2d.Thm_Formalism_MainNotions_LemmaBAlt_PLc_succ
import Theorems.hex_3a.hex_c7.Thm_Formalism_MainNotions_LemmaBAlt_TNc_succ
import Theorems.hex_56.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_PLc_zero
import Theorems.hex_58.hex_30.Thm_Formalism_MainNotions_LemmaBAlt_TNc_zero
import Theorems.hex_e5.hex_38.Thm_Formalism_MainNotions_LemmaBAlt_colStep_same
import Theorems.hex_70.hex_72.Thm_Formalism_MainNotions_LemmaBAlt_TNc_card
import Theorems.hex_95.hex_ad.Thm_Formalism_MainNotions_LemmaBAlt_condUS_vec
import Theorems.hex_5f.hex_a5.Thm_Formalism_MainNotions_LemmaBAlt_condUS_cov
import Theorems.hex_e3.hex_3f.Thm_Formalism_MainNotions_LemmaBAlt_nomL_X
import Theorems.hex_ea.hex_91.Thm_Formalism_MainNotions_LemmaBAlt_nomL_0
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_0c.hex_e4.Thm_Formalism_MainNotions_LemmaBAlt_B2_eq_empty_iff_split
import Theorems.hex_de.hex_27.Thm_Formalism_MainNotions_LemmaBAlt_costly_iff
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open B2
variable {N r K : ℕ} (R : Type) [CommRing R]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (H : ColOK LL mu c)
    (hdom : ∀ i, Dominant (mu i)) (j : ℕ) (hj : j ≤ N) :
    SgW R LL mu c j = fun J => PLc R mu c j (Jp J) * TNc R mu c j (Jt J) := by
  classical
  induction j with
  | zero =>
    funext J
    simp only [SgW, PLc_zero, TNc_zero]
    unfold extOne
    by_cases hJ : J = ∅
    · subst hJ; simp [Jp, Jt]
    · rw [if_neg hJ]
      have := (eq_empty_iff_split J).not.mp hJ
      by_cases h1 : Jp J = ∅
      · rw [if_neg (fun h2 => this ⟨h1, h2⟩)]; simp
      · rw [if_neg h1]; simp
  | succ j ih =>
    have h : j < N := hj
    have ih' := ih (by omega)
    funext J
    simp only [SgW, dif_pos h]
    rw [ih', PLc_succ R mu hdom c j h, TNc_succ R mu hdom c j h]
    have hci := costly_iff mu c j h
    have hca : ∀ a : Fin r, (Fin.castAdd K a).val < r := fun a => by simp
    have hna : ∀ b : Fin K, r ≤ (Fin.natAdd r b).val := fun b => by simp
    have htn0 : 1 ≤ c → colH (mu ⟨j, by omega⟩) c ≤ r → ∀ J'', J'' ≠ ∅ → TNc R mu c j J'' = 0 := by
      intro hc hr J'' hne
      by_contra hh
      have := TNc_card R LL mu c H hdom hc j (by omega) J'' hh
      exact hne (Finset.card_eq_zero.mp (by omega))
    by_cases h1 : colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c
    · obtain ⟨hv, hN⟩ := H.rise j h h1
      have cc : IsCostly mu c ⟨j, h⟩ ↔ r ≤ colH (mu ⟨j, by omega⟩) c := by
        rw [hci]; constructor
        · rintro (⟨_, x⟩ | ⟨x, _⟩) <;> omega
        · intro x; exact Or.inl ⟨h1, x⟩
      by_cases hc : 1 ≤ c
      · by_cases hr : r ≤ colH (mu ⟨j, by omega⟩) c
        · rw [colStep_same c _ _ (by omega) _ (PLc R mu c j)]
          simp only [colStep, if_pos h1, if_pos hc,
            if_pos (show colH (mu ⟨j, by omega⟩) c - r < colH (mu ⟨j + 1, by omega⟩) c - r by omega)]
          rw [wedge_split_tan _ (fun a => nomL_0 R LL mu c _ _ (by
            rw [condUS_vec LL _ _ hv, cc]; have := hca a; intro e; have := e.mpr hr; omega))]
          congr 2
          funext b
          exact nomL_X R LL mu c _ _ (by rw [condUS_vec LL _ _ hv, cc]; exact iff_of_true (hna b) hr)
        · rw [colStep_same c _ _ (by omega) _ (TNc R mu c j)]
          simp only [colStep, if_pos h1, if_pos hc,
            if_pos (show min (colH (mu ⟨j, by omega⟩) c) r < min (colH (mu ⟨j + 1, by omega⟩) c) r by omega)]
          rw [wedge_split_pl _ (fun b => nomL_0 R LL mu c _ _ (by
            rw [condUS_vec LL _ _ hv, cc]; intro e; exact hr (e.mp (hna b)))) _ _ (htn0 hc (by omega))]
          congr 2
          funext a
          exact nomL_X R LL mu c _ _ (by
            rw [condUS_vec LL _ _ hv, cc]; exact iff_of_false (by have := hca a; omega) hr)
      · have hd := H.dual hc j (by omega)
        rw [colStep_same c _ _ (by omega) _ (PLc R mu c j)]
        simp only [colStep, if_pos h1, if_neg hc,
          if_pos (show colH (mu ⟨j, by omega⟩) c - r < colH (mu ⟨j + 1, by omega⟩) c - r by omega)]
        rw [contr_split_tan _ (fun a => nomL_0 R LL mu c _ _ (by
          rw [condUS_vec LL _ _ hv, cc]; have := hca a; intro e; have := e.mpr (by omega); omega))]
        congr 2
        funext b
        exact nomL_X R LL mu c _ _ (by rw [condUS_vec LL _ _ hv, cc]; exact iff_of_true (hna b) (by omega))
    · by_cases h3 : colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c
      · obtain ⟨hv, hP⟩ := H.fall j h h3
        have cc : IsCostly mu c ⟨j, h⟩ ↔ colH (mu ⟨j, by omega⟩) c ≤ r := by
          rw [hci]; constructor
          · rintro (⟨x, _⟩ | ⟨_, x⟩) <;> omega
          · intro x; exact Or.inr ⟨h3, x⟩
        by_cases hc : 1 ≤ c
        · by_cases hr : colH (mu ⟨j, by omega⟩) c ≤ r
          · rw [colStep_same c _ _ (by omega) _ (TNc R mu c j)]
            simp only [colStep, if_neg h1, if_pos h3, if_pos hc,
              if_neg (show ¬ min (colH (mu ⟨j, by omega⟩) c) r < min (colH (mu ⟨j + 1, by omega⟩) c) r by omega),
              if_pos (show min (colH (mu ⟨j + 1, by omega⟩) c) r < min (colH (mu ⟨j, by omega⟩) c) r by omega)]
            rw [contr_split_pl _ (fun b => nomL_0 R LL mu c _ _ (by
              rw [condUS_cov LL _ _ hv, cc]; have := hna b; intro e; have := e.mpr hr; omega)) _ _ (htn0 hc hr)]
            congr 2
            funext a
            exact nomL_X R LL mu c _ _ (by rw [condUS_cov LL _ _ hv, cc]; exact iff_of_true (hca a) hr)
          · rw [colStep_same c _ _ (by omega) _ (PLc R mu c j)]
            simp only [colStep, if_neg h1, if_pos h3, if_pos hc,
              if_neg (show ¬ colH (mu ⟨j, by omega⟩) c - r < colH (mu ⟨j + 1, by omega⟩) c - r by omega),
              if_pos (show colH (mu ⟨j + 1, by omega⟩) c - r < colH (mu ⟨j, by omega⟩) c - r by omega)]
            rw [contr_split_tan _ (fun a => nomL_0 R LL mu c _ _ (by
              rw [condUS_cov LL _ _ hv, cc]; intro e; exact hr (e.mp (hca a))))]
            congr 2
            funext b
            exact nomL_X R LL mu c _ _ (by
              rw [condUS_cov LL _ _ hv, cc]; exact iff_of_false (by have := hna b; omega) hr)
        · have hd := H.dual hc j (by omega)
          have hd' := H.dual hc (j + 1) (by omega)
          rw [colStep_same c _ _ (by omega) _ (PLc R mu c j)]
          simp only [colStep, if_neg h1, if_pos h3, if_neg hc,
            if_neg (show ¬ colH (mu ⟨j, by omega⟩) c - r < colH (mu ⟨j + 1, by omega⟩) c - r by omega),
            if_pos (show colH (mu ⟨j + 1, by omega⟩) c - r < colH (mu ⟨j, by omega⟩) c - r by omega)]
          rw [wedge_split_tan _ (fun a => nomL_0 R LL mu c _ _ (by
            rw [condUS_cov LL _ _ hv, cc]; intro e; have := e.mp (hca a); omega))]
          congr 2
          funext b
          exact nomL_X R LL mu c _ _ (by
            rw [condUS_cov LL _ _ hv, cc]; exact iff_of_false (by have := hna b; omega) (by omega))
      · have e : colH (mu ⟨j, by omega⟩) c = colH (mu ⟨j + 1, by omega⟩) c := by omega
        rw [colStep_same c _ _ e, colStep_same c _ _ (by rw [e]), colStep_same c _ _ (by rw [e])]
end Formalism.MainNotions.LemmaBAlt
