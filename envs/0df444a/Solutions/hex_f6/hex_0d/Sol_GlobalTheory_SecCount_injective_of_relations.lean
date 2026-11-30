-- Prove2me | solution 1 for GlobalTheory.SecCount.injective_of_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:47.971129+00:00
-- url     : https://prove2.me/submissions/0ae8719b-a5d2-46f6-9415-f1c118d65d98

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Theorems.hex_1c.hex_cd.Thm_GlobalTheory_SecCount_injective_of_indep_image
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open GlobalTheory GlobalTheory.SecCount
open MvPolynomial
namespace GlobalTheory.SecCount
theorem _root_.solution {K Γ L : Type} [Field K] [CommRing Γ] [IsDomain Γ] [Algebra K Γ] [Field L]
    [Algebra K L] {D N : ℕ} (hΓ : Algebra.trdeg K Γ ≤ D) (ψ : Γ →ₐ[K] L) (t : Fin D × Fin N → L)
    (ht : AlgebraicIndependent K t) (y : Fin N → Γ) (k₁ : Fin N) (hy : ψ (y k₁) = 1)
    (hrel : ∀ i, ∑ k, t (i, k) * ψ (y k) = 0) : Function.Injective ψ := by
  classical
  let M := AlgebraicIndependent.matroid K L
  obtain ⟨B, hB⟩ := M.exists_isBasis (Set.range ψ) (Set.subset_univ _)
  let U : Set (Fin D × Fin N) := {p | p.2 = k₁}
  let S : Set L := B ∪ t '' Uᶜ
  have hcl : ∀ x, x ∈ M.closure S ↔ x ∈ Subalgebra.algebraicClosure (Algebra.adjoin K S) L := fun x => by
    rw [AlgebraicIndependent.matroid_closure_eq]; rfl
  have hψ : ∀ g, ψ g ∈ Subalgebra.algebraicClosure (Algebra.adjoin K S) L := fun g =>
    (hcl _).1 (M.closure_subset_closure Set.subset_union_left (hB.subset_closure ⟨g, rfl⟩))
  have hV : ∀ p : Fin D × Fin N, p.2 ≠ k₁ → t p ∈ Subalgebra.algebraicClosure (Algebra.adjoin K S) L := fun p hp =>
    (hcl _).1 (M.subset_closure S (Set.subset_univ _) (Or.inr ⟨p, hp, rfl⟩))
  have hsub : Set.range t ⊆ M.closure S := by
    rintro _ ⟨⟨i, k⟩, rfl⟩
    rw [hcl]
    by_cases hk : k = k₁
    · subst hk
      have h := hrel i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hy, mul_one] at h
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem (sum_mem fun k' hk' => mul_mem (hV (i, k') (Finset.ne_of_mem_erase hk')) (hψ _))
    · exact hV _ hk
  have hind : M.Indep (Set.range t) := ht.coe_range
  have h1 : (Set.range t).encard ≤ B.encard + (t '' Uᶜ).encard := by
    calc (Set.range t).encard = M.eRk (Set.range t) := hind.eRk_eq_encard.symm
      _ ≤ M.eRk (M.closure S) := M.eRk_mono hsub
      _ = M.eRk S := M.eRk_closure_eq S
      _ ≤ S.encard := M.eRk_le_encard S
      _ ≤ _ := Set.encard_union_le _ _
  have h2 : (Set.range t).encard = D + (t '' Uᶜ).encard := by
    rw [← Set.image_univ, ← Set.union_compl_self U, Set.image_union,
      Set.encard_union_eq ((Set.disjoint_image_iff ht.injective).2 disjoint_compl_right)]
    congr 1
    rw [ht.injective.encard_image]
    have : U = Set.range fun i : Fin D => (i, k₁) := by
      ext ⟨i, k⟩
      simp [U, eq_comm]
    rw [this, ← Set.image_univ, Function.Injective.encard_image (fun a b h => congrArg Prod.fst h)]
    simp
  have h3 : (D : ℕ∞) ≤ B.encard := by
    rw [h2] at h1
    exact (ENat.add_le_add_iff_right (Set.toFinite _).encard_lt_top.ne).1 h1
  obtain ⟨B', hB'B, hB'⟩ := Set.exists_subset_encard_eq h3
  have hfin : B'.Finite := Set.finite_of_encard_eq_coe hB'
  have : Finite B' := hfin
  have hlift : ∀ x : B', ∃ g, ψ g = x := fun x => hB.subset (hB'B x.2)
  choose b hb using hlift
  refine injective_of_indep_image b ?_ ψ ?_
  · rw [← Set.cast_ncard hfin, Set.ncard, hB']
    simpa using hΓ
  · have : ψ ∘ b = ((↑) : B' → L) := funext hb
    rw [this]
    exact hB.indep.subset hB'B
end GlobalTheory.SecCount
