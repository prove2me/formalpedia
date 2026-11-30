-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:26:31.627076+00:00
-- url     : https://prove2.me/submissions/5d4047fc-9098-4d0d-9fde-8cd08a7a7720

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_89.hex_36.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_MT_of_marked
import Theorems.hex_b5.hex_84.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_mem
import Theorems.hex_ca.hex_89.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_lt
import Theorems.hex_a6.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_surj
import Theorems.hex_1a.hex_63.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_next
import Theorems.hex_94.hex_70.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_succ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n']
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (TT : Finset (Fin n')) (r u M : ℕ) (hn : Even n') (hu : 1 ≤ u)
    (hcond : Formalism.G0.CondTiles n' (TT.map Fin.valEmbedding) r u M) (hMt : M + 1 < n' / ((6 * r + 1) * u)) :
    ∃ (J : ℕ) (B : ℤ → ℤ) (sidx : ℤ → ℕ), bf_Seq TT r u M J B sidx := by
  have hJ : 1 ≤ (bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card := by
    obtain ⟨j', _, hM⟩ := hcond 0 (by omega)
    exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), hM⟩⟩
  have hJ' : (0 : ℤ) < ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ) := by
    exact_mod_cast hJ
  have ha : ∀ j : ℤ, (j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat <
      (bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card := by
    intro j
    have h1 := Int.emod_nonneg j hJ'.ne'
    have h2 := Int.emod_lt_of_pos j hJ'
    omega
  have hE0 : (0 : ℤ) < ((6 * r + 1 : ℕ) : ℤ) * u := by
    have : 0 < (6 * r + 1) * u := Nat.mul_pos (by omega) hu
    exact_mod_cast this
  have hsn : ∀ s : ℕ, s < n' / ((6 * r + 1) * u) →
      (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) + ((6 * r + 1 : ℕ) : ℤ) * u ≤ n' := by
    intro s hs
    have h1 : (s + 1) * ((6 * r + 1) * u) ≤ n' :=
      le_trans (Nat.mul_le_mul_right _ hs) (Nat.div_mul_le_self _ _)
    have := (Nat.cast_le (α := ℤ)).2 h1
    push_cast at this ⊢
    linarith
  have hnlt : (n' : ℤ) < ((n' / ((6 * r + 1) * u) : ℕ) : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) +
      ((6 * r + 1 : ℕ) : ℤ) * u := by
    have h1 := Nat.lt_mul_div_succ n' (Nat.mul_pos (show 0 < 6 * r + 1 by omega) hu)
    have := (Nat.cast_lt (α := ℤ)).2 h1
    push_cast at this ⊢
    linarith
  refine ⟨(bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card,
    fun j => (n' : ℤ) * (j / ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)) +
      (bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))
        (j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat : ℤ) *
        (((6 * r + 1 : ℕ) : ℤ) * u),
    fun j => bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))
        (j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat,
    hJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := j) hJ').1 ⟨rfl, rfl⟩
    obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique
      (a := j + ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ))
      (q := j / ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ) + 1)
      (r := j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)) hJ').2
      ⟨by linarith, h2, h3⟩
    simp only [e1, e2]
    ring
  · intro j
    have hm := mem_filter.1 (bf_ms_mem (ha j))
    exact bf_MT_of_marked TT r u hn _ (mem_range.1 hm.1) hm.2 _
  · intro j
    have hm := mem_range.1 (mem_filter.1 (bf_ms_mem (ha j))).1
    rcases bf_succ _ hJ j with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · simp only [e1, e2]
      have h1 := bf_ms_lt (Nat.lt_succ_self _) e3
      have h2 : ((bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))
          (j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat : ℤ) + 1) ≤
          (bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))
          ((j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat + 1) : ℤ) := by
        exact_mod_cast h1
      have h3 := mul_le_mul_of_nonneg_right h2 hE0.le
      linarith
    · simp only [e1, e2]
      have h1 := hsn _ hm
      have h2 : (0 : ℤ) ≤ (bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u)) 0 : ℤ) *
          (((6 * r + 1 : ℕ) : ℤ) * u) := by positivity
      linarith
  · intro j
    obtain ⟨n1, n2⟩ := bf_next hcond hMt (ha j)
    rcases bf_succ _ hJ j with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · simp only [e1, e2]
      have h1 := n1 e3
      have h2 : (bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))
          ((j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat + 1) : ℤ) ≤
          (bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))
          (j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat : ℤ) + M + 1 := by
        exact_mod_cast h1
      have h3 := mul_le_mul_of_nonneg_right h2 hE0.le
      push_cast
      push_cast at h3 hE0
      linarith
    · simp only [e1, e2]
      have h1 := n2 e3
      have h2 : (bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u)) 0 : ℤ) +
          ((n' / ((6 * r + 1) * u) : ℕ) : ℤ) ≤
          (bf_ms (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))
          (j % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat : ℤ) + M + 1 := by
        exact_mod_cast h1
      have h3 := mul_le_mul_of_nonneg_right h2 hE0.le
      have h4 : ((M + 2 : ℕ) : ℤ) = (M : ℤ) + 2 := by push_cast; ring
      rw [h4]
      linarith
  · intro j
    have hm := mem_filter.1 (bf_ms_mem (ha j))
    exact ⟨mem_range.1 hm.1, hm.2, _, rfl⟩
  · intro s hs hM
    obtain ⟨a, ha1, ha2⟩ := bf_ms_surj (mem_filter.2 ⟨mem_range.2 hs, hM⟩)
    refine ⟨(a : ℤ), ?_⟩
    have : ((a : ℤ) % ((bf_MS (TT.map Fin.valEmbedding) r u (n' / ((6 * r + 1) * u))).card : ℤ)).toNat = a := by
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha1)]
      rfl
    simp only [this]
    exact ha2
end Formalism.MainNotions.G.WittFrameLocaliserOrders
