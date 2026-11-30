-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.frobpin_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:58:48.398131+00:00
-- url     : https://prove2.me/submissions/06399a1c-8fdc-4919-bcab-5b98c57bc96d

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Theorems.hex_36.hex_95.Thm_Formalism_MainNotions_N_Ln34_frobpin_iter_mem
import Theorems.hex_e0.hex_74.Thm_Formalism_MainNotions_N_Ln34_frobpin_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (I : Ideal A) [IsAdicComplete I M] (f : M →+ M)
    (hf : ∀ k : ℕ, ∀ y ∈ (I ^ k • ⊤ : Submodule A M), f y ∈ (I ^ (k + 1) • ⊤ : Submodule A M))
    (b : M) : ∃! y : M, f y - y = b := by
  have hit := frobpin_iter_mem I f hf
  have htop : ∀ y : M, y ∈ (I ^ 0 • ⊤ : Submodule A M) := by
    intro y
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  have hfix : ∀ y : M, f y = y → y = 0 := by
    intro y hy
    refine IsHausdorff.haus (inferInstance : IsHausdorff I M) y (fun k => ?_)
    have h1 : (⇑f)^[k] y = y := Function.iterate_fixed hy k
    have h2 := hit k 0 y (htop y)
    rw [h1, zero_add] at h2
    exact SModEq.sub_mem.2 (by simpa using h2)
  let S : ℕ → M := fun k => ∑ i ∈ Finset.range k, (⇑f)^[i] b
  have hS : ∀ k, f (S k) - S k = (⇑f)^[k] b - b := by
    intro k
    have e1 : f (S k) = ∑ i ∈ Finset.range k, (⇑f)^[i + 1] b := by
      simp only [S, map_sum]
      exact Finset.sum_congr rfl (fun i _ => (Function.iterate_succ_apply' _ _ _).symm)
    rw [e1]
    simp only [S]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => (⇑f)^[i] b) k,
      Function.iterate_zero_apply]
  have hbk : ∀ k, (⇑f)^[k] b ∈ (I ^ k • ⊤ : Submodule A M) := by
    intro k
    simpa using hit k 0 b (htop b)
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → S m ≡ S n [SMOD (I ^ m • ⊤ : Submodule A M)] := by
    intro m n hmn
    refine SModEq.sub_mem.2 ?_
    have e : S m - S n = -(∑ i ∈ Finset.Ico m n, (⇑f)^[i] b) := by
      simp only [S]
      rw [Finset.sum_Ico_eq_sub _ hmn, neg_sub]
    rw [e]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi => ?_))
    exact frobpin_mono I (Finset.mem_Ico.1 hi).1 (hbk i)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I M) hcauchy
  have hex : f (-L) - -L = b := by
    have hz : f (-L) - -L - b = 0 := by
      refine IsHausdorff.haus (inferInstance : IsHausdorff I M) _ (fun k => SModEq.sub_mem.2 ?_)
      rw [sub_zero]
      have hk : S k - L ∈ (I ^ k • ⊤ : Submodule A M) := SModEq.sub_mem.1 (hL k)
      have e : f (-L) - -L - b = f (S k - L) - (S k - L) - (⇑f)^[k] b := by
        rw [show (⇑f)^[k] b = f (S k) - S k + b by rw [hS k]; abel, map_sub, map_neg]
        abel
      rw [e]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ hk) (hbk k)
      exact frobpin_mono I (Nat.le_succ k) (hf k _ hk)
    exact sub_eq_zero.1 hz
  refine ⟨-L, hex, fun y hy => ?_⟩
  have h0 : f (y - -L) = y - -L := by
    refine sub_eq_zero.1 ?_
    rw [map_sub]
    calc f y - f (-L) - (y - -L) = (f y - y) - (f (-L) - -L) := by abel
      _ = 0 := by rw [hy, hex, sub_self]
  exact sub_eq_zero.1 (hfix _ h0)
end Formalism.MainNotions.N.Ln34
