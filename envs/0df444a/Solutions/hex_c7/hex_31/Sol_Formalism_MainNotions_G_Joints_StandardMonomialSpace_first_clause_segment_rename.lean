-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.first_clause_segment_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:54:57.698508+00:00
-- url     : https://prove2.me/submissions/20f90eb7-2013-4fe2-a357-577ab2fb084b

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_e9.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_strictMono
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_21.hex_28.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_surj
import Theorems.hex_c2.hex_01.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_seg_val
import Theorems.hex_29.hex_e3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segRen_mul
import Theorems.hex_92.hex_fa.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_standard_polynomial_mem_bounds
import Theorems.hex_86.hex_82.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_pol_vars_deg
import Theorems.hex_8e.hex_ad.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_crit_alt
import Theorems.hex_57.hex_bd.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_word_ord
import Theorems.hex_8f.hex_d1.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_ord_proj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_90.hex_a9.Thm_Formalism_MainNotions_SelectionLemmas_space_criterion_clause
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [NeZero r] {K : ℕ} [NeZero K] (R : Type) [CommRing R] [IsDomain R]
    (hA3 : ∀ (N n : ℕ) [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ) (th M : Fin N → ℤ), A3at R N n LL B th M)
    (m : ℤ → ℤ) (th o : ℤ → ℝ) :
    XX' R r K F j m th o =
      Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs F j K m th o)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    refine ord_proj F j R (fun n _ b P I hI => (standard_polynomial_mem_bounds (segLL F j) b (hA3 _ n _ b) P I hI).1) m th o x ?_ hx2
    refine Submodule.span_le.mpr ?_ hx1
    rintro _ ⟨A, G, M, hA, hG, hc, rfl⟩
    exact crit_alt F j R hA3 m th A G M hA hG hc
  · unfold XXZ
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨q, hq, I', I'', hI', hI'', rfl⟩, rfl⟩
    obtain ⟨b', b'', ⟨P1, h1⟩, ⟨P2, h2⟩, hcond⟩ := hq
    obtain ⟨nu, ka⟩ := q
    simp only at h1 h2 hcond hI' hI''
    subst h1
    subst h2
    have u1 := standard_polynomial_mem_bounds (segLL F j) b' (hA3 _ r _ b') P1 I' hI'
    have u2 := standard_polynomial_mem_bounds (segLL F j) b'' (hA3 _ K _ b'') P2 I'' hI''
    have e : (segRen F j R (r + K)).toLinearMap (PsiPl R P1.mu I' * PsiTan R P2.mu I'') =
        plEmb R r K (segRen F j R r (Psi R P1.mu I')) * nmEmb R r K (segRen F j R K (Psi R P2.mu I'')) :=
      segRen_mul F j _ _
    rw [SetLike.mem_coe, e]
    let M : ℤ → ℤ := Function.extend (segE F j)
      (fun i => if Even (segE F j i) then P2.mu i.succ 0 else P2.mu i.castSucc 0) 0
    have hM : ∀ i, M (segE F j i) = if Even (segE F j i) then P2.mu i.succ 0 else P2.mu i.castSucc 0 :=
      fun i => (segE_strictMono F j).injective.extend_apply _ _ i
    refine space_criterion_clause R n' r K F j m th o _ _ M ?_ ?_ ?_ ?_
    · refine mem_supported.mpr fun v hv => ?_
      obtain ⟨u, _, rfl⟩ := mem_vars_rename _ _ (Finset.mem_coe.mp hv)
      exact segE_mem F j u.1
    · refine mem_supported.mpr fun v hv => ?_
      obtain ⟨u, hu, rfl⟩ := mem_vars_rename _ _ (Finset.mem_coe.mp hv)
      exact ⟨segE_mem F j u.1, fun hW => pol_vars_deg u2.1 hu ((hcond u.1).1 hW)⟩
    · intro x hx hW
      obtain ⟨i, rfl⟩ := segE_surj F j hx
      obtain ⟨sA1, sA2, -, -⟩ := seg_val F j (Psi R P1.mu I') i
      obtain ⟨-, -, sG3, sG4⟩ := seg_val F j (Psi R P2.mu I'') i
      obtain ⟨cE, cO, cR⟩ := (hcond i).2 hW
      rw [sA1, sA2, sG3, sG4, hM]
      refine ⟨fun he => ⟨?_, ?_⟩, fun he => ⟨?_, ?_⟩, ?_⟩
      · rw [if_pos he]; exact (u2.2 i.succ).2
      · rw [if_pos he]; exact le_trans (WithTop.coe_le_coe.mpr (cE he).1) (u1.2 i.castSucc).1
      · rw [if_neg he]; exact (u2.2 i.castSucc).2
      · rw [if_neg he]; exact le_trans (WithTop.coe_le_coe.mpr (cO he).1) (u1.2 i.succ).1
      · intro z hz
        have h := (u1.2 i.castSucc).1
        rw [hz] at h
        have h' : P1.mu i.castSucc (lastIdx r) ≤ z := WithTop.coe_le_coe.mp h
        exact cR.trans (by exact_mod_cast h')
    · intro mm hmm x hx hW
      obtain ⟨i, rfl⟩ := segE_surj F j hx
      obtain ⟨cE, cO, cR⟩ := (hcond i).2 hW
      rw [word_ord F j b' b'' _ u1.1 _ u2.1 mm hmm i]
      split_ifs with he
      · exact (cE he).2
      · exact (cO he).2
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
