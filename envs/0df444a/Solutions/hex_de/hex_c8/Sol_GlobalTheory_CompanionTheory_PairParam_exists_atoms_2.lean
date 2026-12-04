-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PairParam.exists_atoms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:38:09.690158+00:00
-- url     : https://prove2.me/submissions/ae687f74-585c-40ee-b986-cea958e4a9ff

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
import Theorems.hex_84.hex_e0.Thm_GlobalTheory_CompanionTheory_PairParam_aeval_intertwine
import Theorems.hex_a8.hex_dd.Thm_GlobalTheory_CompanionTheory_PairParam_invariant_eq_ker
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_CompanionTheory_PairParam_ker_le_of_dvd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_a1.hex_5c.Thm_UpperTheory_Reformulated_B_AevalIntertwining_aeval_intertwine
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.PairParam
theorem _root_.solution [FiniteDimensional K V] (f : Module.End K V) (hs : Squarefree f.charpoly) :
    ∃ (A : Type) (_ : Finite A) (L : A → Submodule K V), iSupIndep L ∧ (∀ i, L i ≠ ⊥) ∧
      (∀ i, ∀ x ∈ L i, f x ∈ L i) ∧
      ∀ W : Submodule K V, (∀ x ∈ W, f x ∈ W) → ∃ I : Set A, W = ⨆ i ∈ I, L i := by
  classical
  have hm : f.charpoly.Monic := LinearMap.charpoly_monic f
  let F := (UniqueFactorizationMonoid.normalizedFactors f.charpoly).toFinset
  let Lk : K[X] → Submodule K V := fun P => LinearMap.ker (aeval f P)
  have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm.ne_zero).1 hs
  have hprod : ∏ P ∈ F, P = f.charpoly := by
    have h1 : F.val = UniqueFactorizationMonoid.normalizedFactors f.charpoly := by
      simp only [F, Multiset.toFinset_val, hnd.dedup]
    rw [Finset.prod, h1, Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero,
      hm.normalize_eq_self]
  have hirr : ∀ P ∈ F, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hP)
  have hnorm : ∀ P ∈ F, normalize P = P := fun P hP =>
    UniqueFactorizationMonoid.normalize_normalized_factor P (Multiset.mem_toFinset.1 hP)
  have hcop : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne => by
    refine ((hirr P hP).coprime_iff_not_dvd).2 fun hd => hne ?_
    exact dvd_antisymm_of_normalize_eq (hnorm P hP) (hnorm Q hQ) hd ((hirr P hP).dvd_symm (hirr Q hQ) hd)
  have hker : ∀ s : Finset K[X], s ⊆ F → LinearMap.ker (aeval f (∏ P ∈ s, P)) = ⨆ P ∈ s, Lk P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, map_one, Finset.notMem_empty, iSup_false, iSup_bot]
      exact LinearMap.ker_id
    | insert a s ha ih =>
      intro hsF
      have hs' : s ⊆ F := (Finset.subset_insert a s).trans hsF
      have haF : a ∈ F := hsF (Finset.mem_insert_self a s)
      rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime, ih hs', Finset.iSup_insert]
      exact IsCoprime.prod_right fun b hb => hcop a haF b (hs' hb) fun h => ha (h ▸ hb)
  have htop : ⨆ P ∈ F, Lk P = ⊤ := by
    rw [← hker F subset_rfl, hprod, LinearMap.aeval_self_charpoly, LinearMap.ker_zero]
  let A := {P : K[X] // P ∈ F ∧ Lk P ≠ ⊥}
  haveI : Finite A := Finite.of_injective (fun a : A => (⟨a.1, a.2.1⟩ : F))
    (fun a b h => Subtype.ext (congrArg (fun z : {x // x ∈ F} => z.1) h))
  let L : A → Submodule K V := fun a => Lk a.1
  refine ⟨A, inferInstance, L, ?_, fun a => a.2.2, fun a x hx => ?_, fun W hW => ?_⟩
  · intro a
    have hle : ⨆ j, ⨆ (_ : j ≠ a), L j ≤ LinearMap.ker (aeval f (∏ P ∈ F.erase a.1, P)) := by
      rw [hker _ (Finset.erase_subset _ _)]
      refine iSup₂_le fun j hj => ?_
      exact le_iSup₂_of_le j.1 (Finset.mem_erase.2 ⟨fun h => hj (Subtype.ext h), j.2.1⟩) le_rfl
    refine Disjoint.mono_right hle (disjoint_ker_aeval_of_isCoprime f ?_)
    exact IsCoprime.prod_right fun Q hQ =>
      hcop _ a.2.1 _ (Finset.mem_of_mem_erase hQ) (Finset.ne_of_mem_erase hQ).symm
  · have h1 : aeval f a.1 (f x) = f (aeval f a.1 x) := (aeval_intertwine f f f (fun _ => rfl) a.1 x).symm
    have h2 : aeval f a.1 x = 0 := hx
    show aeval f a.1 (f x) = 0
    rw [h1, h2, map_zero]
  · obtain ⟨p, q, hpq, hWe⟩ := invariant_eq_ker f hs W hW
    refine ⟨{a | a.1 ∣ p}, ?_⟩
    have h1 : ⨆ i ∈ {a : A | a.1 ∣ p}, L i ≤ W := by
      rw [hWe]
      exact iSup₂_le fun i hi => ker_le_of_dvd f hi
    have h2 : (⊤ : Submodule K V) ≤ (⨆ i ∈ {a : A | a.1 ∣ p}, L i) ⊔ ⨆ P ∈ F.filter (fun P => ¬ P ∣ p), Lk P := by
      rw [← htop]
      refine iSup₂_le fun P hP => ?_
      by_cases hd : P ∣ p
      · by_cases hb : Lk P = ⊥
        · rw [hb]; exact bot_le
        · exact le_sup_of_le_left (le_iSup₂_of_le (⟨P, hP, hb⟩ : A) hd le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le P (Finset.mem_filter.2 ⟨hP, hd⟩) le_rfl)
    have h3 : ⨆ P ∈ F.filter (fun P => ¬ P ∣ p), Lk P ≤ LinearMap.ker (aeval f q) := by
      refine iSup₂_le fun P hP => ?_
      obtain ⟨hPF, hPp⟩ := Finset.mem_filter.1 hP
      have hd : P ∣ p * q := by
        rw [hpq, ← hprod]
        exact Finset.dvd_prod_of_mem _ hPF
      exact ker_le_of_dvd f (((hirr P hPF).prime.dvd_or_dvd hd).resolve_left hPp)
    have hco : IsCoprime p q := by
      rw [← hpq] at hs
      exact (squarefree_mul_iff.1 hs).1.isCoprime
    have hdis := disjoint_ker_aeval_of_isCoprime f hco
    refine le_antisymm (fun x hx => ?_) h1
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h2 (Submodule.mem_top (x := x)))
    have hyW := h1 hy
    have hzW : z ∈ W := by simpa using W.sub_mem hx hyW
    have hz0 : z = 0 := by
      rw [hWe] at hzW
      exact (Submodule.disjoint_def.1 hdis) z hzW (h3 hz)
    rw [hz0, add_zero]
    exact hy
end GlobalTheory.CompanionTheory.PairParam
