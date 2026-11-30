-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.cn_sort
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:53.597208+00:00
-- url     : https://prove2.me/submissions/a8fc78eb-bf05-4e90-92ea-d95352248852

import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
import Theorems.hex_de.hex_38.Thm_Formalism_MainNotions_G_ExtremalProjector_idxOf_append_first
import Theorems.hex_a5.hex_11.Thm_Formalism_MainNotions_G_ExtremalProjector_idxOf_append_second
import Theorems.hex_36.hex_10.Thm_Formalism_MainNotions_G_ExtremalProjector_idxOf_append_third
import Theorems.hex_3e.hex_64.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_idx_lt
import Theorems.hex_32.hex_90.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_key
import Theorems.hex_6c.hex_91.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_meas_lt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_cb.hex_3a.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_NO_swap
import Theorems.hex_de.hex_a3.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_decomp
import Theorems.hex_fa.hex_da.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_ne
import Theorems.hex_02.hex_33.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_notMem
import Theorems.hex_62.hex_e0.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_posR_braid
import Theorems.hex_63.hex_35.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_posR_swap
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_79.Thm_P2M_Formalism_MainNotions_G_ExtremalProjector_cn_NO_braid__1a01b8205924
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution {j : ℕ} : ∀ (m : ℕ) (l : List (Fin n × Fin n)), NO n j l → meas j l < m →
    ∃ lF lG, Steps n l (lF ++ lG) ∧ NO n j (lF ++ lG) ∧ (∀ r ∈ lF, r.1.val = j) ∧ (∀ r ∈ lG, r.1.val ≠ j) := by
  intro m
  induction m with
  | zero => intro l _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro l hNO hm
    rcases cn_decomp (fun r : Fin n × Fin n => r.1.val = j) l with
      ⟨lF, lG, rfl, hF, hG⟩ | ⟨l1, ⟨b, c⟩, ⟨j', d⟩, lF, lG, rfl, hg, hf, hF, hG⟩
    · exact ⟨lF, lG, .refl, hNO, hF, hG⟩
    · simp only at hg hf
      have hnd := hNO.1
      have hgm := hNO.2.1 (b, c) (by simp)
      have hfm := hNO.2.1 (j', d) (by simp)
      simp only at hgm hfm
      have hx : (b, c) ∉ l1 := cn_notMem hnd (by simp)
      have hy : (j', d) ∉ l1 := cn_notMem hnd (by simp)
      have hxy : (b, c) ≠ (j', d) := cn_ne (by omega)
      have Pg := idxOf_append_first l1 ((j', d) :: (lF ++ lG)) (b, c) hx
      have Pf := idxOf_append_second l1 (lF ++ lG) (b, c) (j', d) hxy hy
      by_cases hdb : d = b
      · exfalso
        subst hdb
        have t := hNO.2.2.2 j' d c (by omega) hfm.2 hgm.2
        rw [Pg, Pf] at t
        omega
      by_cases hdc : d = c
      · subst hdc
        have t := hNO.2.2.2 j' b d (by omega) (by omega) hgm.2
        rw [Pg, Pf] at t
        cases lF with
        | nil =>
          exfalso
          have hA := hNO.2.2.1 j' b (by omega) (by omega)
          rcases List.mem_append.1 hA with hA | hA
          · have := cn_idx_lt l1 ((b, d) :: (j', d) :: ([] ++ lG)) (j', b) hA
            omega
          · rcases List.mem_cons.1 hA with hA | hA
            · exact cn_ne (by omega) hA
            · rcases List.mem_cons.1 hA with hA | hA
              · exact cn_ne (by omega) hA
              · exact hG _ (by simpa using hA) hf
        | cons f2 lF' =>
          obtain ⟨j'', e⟩ := f2
          have hj'' : j''.val = j := hF (j'', e) List.mem_cons_self
          obtain rfl : j'' = j' := Fin.ext (by omega)
          rw [List.cons_append] at hNO hm
          obtain rfl : e = b := cn_key l1 (lF' ++ lG) b d j'' e hNO hf (by omega) hgm.2
          have hab : j'' < e := by
            have : j''.val < e.val := by omega
            exact this
          have hbc : e < d := hgm.2
          have hNO' := cn_NO_braid' l1 (lF' ++ lG) j'' e d hab hbc hNO
          have hz : (j'', e) ∉ l1 := cn_notMem hNO.1 (by simp)
          have hxz : (e, d) ≠ (j'', e) := cn_ne (by omega)
          have hyz : (j'', d) ≠ (j'', e) := cn_ne (by omega)
          have hlt : meas j (l1 ++ (j'', e) :: (j'', d) :: (e, d) :: (lF' ++ lG)) <
              meas j (l1 ++ (e, d) :: (j'', d) :: (j'', e) :: (lF' ++ lG)) := by
            refine cn_meas_lt ?_ (j'', e) hf ?_
            · rintro ⟨u1, u2⟩ hu
              simp only at hu
              rcases cn_posR_braid l1 (lF' ++ lG) e d j'' d j'' e hxy hxz hyz hx hy hz u1 u2 with
                ⟨e1, -, -, -⟩ | ⟨-, -, e3, e4⟩ | ⟨-, -, e3, e4⟩ | ⟨-, -, -, e3, -⟩
              · omega
              · rw [e3, e4]
              · rw [e3, e4]; omega
              · exact e3.le
            · rw [idxOf_append_first l1 _ _ hz, idxOf_append_third l1 _ _ _ _ hxz hyz hz]
              omega
          obtain ⟨lF2, lG2, hs, hr⟩ := ih _ hNO' (by omega)
          exact ⟨lF2, lG2, Relation.ReflTransGen.head (Step.braid' l1 (lF' ++ lG) j'' e d hab hbc) hs, hr⟩
      · have h1 : b ≠ j' := fun h' => by rw [h'] at hg; exact hg hf
        have h3 : c ≠ j' := fun h' => by rw [h'] at hgm; omega
        have hNO' := cn_NO_swap l1 (lF ++ lG) b c j' d h1 (Ne.symm hdb) h3 (Ne.symm hdc) hNO
        have hlt : meas j (l1 ++ (j', d) :: (b, c) :: (lF ++ lG)) <
            meas j (l1 ++ (b, c) :: (j', d) :: (lF ++ lG)) := by
          refine cn_meas_lt ?_ (j', d) hf ?_
          · rintro ⟨u1, u2⟩ hu
            simp only at hu
            rcases cn_posR_swap l1 (lF ++ lG) b c j' d hxy hx hy u1 u2 with
              ⟨e1, -, -, -⟩ | ⟨-, -, e3, e4⟩ | ⟨-, -, e3, -⟩
            · omega
            · rw [e3, e4]; omega
            · exact e3.le
          · rw [idxOf_append_first l1 _ _ hy, Pf]
            omega
        obtain ⟨lF2, lG2, hs, hr⟩ := ih _ hNO' (by omega)
        exact ⟨lF2, lG2, Relation.ReflTransGen.head
          (Step.swap l1 (lF ++ lG) b c j' d h1 (Ne.symm hdb) h3 (Ne.symm hdc)) hs, hr⟩
end Formalism.MainNotions.G.ExtremalProjector
