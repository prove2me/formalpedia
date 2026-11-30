-- Prove2me | solution 1 for GlobalTheory.SelmerFlat.exists_gen_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:08:37.590386+00:00
-- url     : https://prove2.me/submissions/7d35f9e7-b155-4a82-b3ce-0f3d4f7f315a

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type}
namespace GlobalTheory.SelmerFlat
theorem _root_.solution (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O']
    [IsDomain O'] [Algebra O O'] [FaithfulSMul O O'] :
    ∃ (ι : Type) (b : ι → O'), Gen O b ∧ Ind O b := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let I : Ideal O := Ideal.span {ϖ}
  have hI : I.IsMaximal := by
    rw [show I = IsLocalRing.maximalIdeal O from hϖ.maximalIdeal_eq.symm]; infer_instance
  letI := Ideal.Quotient.field I
  let J : Ideal O' := I.map (algebraMap O O')
  have hJ : ∀ x, x ∈ J ↔ algebraMap O O' ϖ ∣ x := fun x => by
    simp only [J, I, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  let B := Module.Basis.ofVectorSpace (O ⧸ I) (O' ⧸ J)
  choose b hb using fun a => Ideal.Quotient.mk_surjective (B a)
  have hs : ∀ (s : Finset _) (r : _ → O), Ideal.Quotient.mk J (∑ a ∈ s, algebraMap O O' (r a) * b a) =
      ∑ a ∈ s, Ideal.Quotient.mk I (r a) • B a := fun s r => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hb, Algebra.smul_def]
    rfl
  have h1 : ∀ c : O', ∃ n ∈ Submodule.span O (Set.range b), ∃ c', c = n + algebraMap O O' ϖ * c' := by
    intro c
    choose r hr using fun a => Ideal.Quotient.mk_surjective (B.repr (Ideal.Quotient.mk J c) a)
    have h := hs (B.repr (Ideal.Quotient.mk J c)).support r
    simp only [hr] at h
    have h' := B.linearCombination_repr (Ideal.Quotient.mk J c)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← h, eq_comm, Ideal.Quotient.eq, hJ] at h'
    obtain ⟨c', hc'⟩ := h'
    refine ⟨_, Submodule.sum_mem _ fun a _ => ?_, c', (sub_eq_iff_eq_add'.1 hc')⟩
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have h2 : ∀ (k : ℕ) (c : O'), ∃ n ∈ Submodule.span O (Set.range b), ∃ c',
      c = n + algebraMap O O' ϖ ^ k * c' := by
    intro k c
    induction k with
    | zero => exact ⟨0, zero_mem _, c, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn, c', rfl⟩ := ih
      obtain ⟨n', hn', c'', rfl⟩ := h1 c'
      refine ⟨n + ϖ ^ k • n', add_mem hn (Submodule.smul_mem _ _ hn'), c'', ?_⟩
      rw [Algebra.smul_def, map_pow]; ring
  have h3 : ∀ (s : Finset _) (r : _ → O), algebraMap O O' ϖ ∣ ∑ a ∈ s, algebraMap O O' (r a) * b a →
      ∀ a ∈ s, ϖ ∣ r a := by
    intro s r h a ha
    rw [← hJ, ← Ideal.Quotient.eq_zero_iff_mem, hs] at h
    have := linearIndependent_iff'.1 B.linearIndependent s _ h a ha
    rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
  have h0 : algebraMap O O' ϖ ≠ 0 := by simpa using hϖ.ne_zero
  have h4 : ∀ (k : ℕ) (s : Finset _) (r : _ → O),
      algebraMap O O' ϖ ^ k ∣ ∑ a ∈ s, algebraMap O O' (r a) * b a → ∀ a ∈ s, ϖ ^ k ∣ r a := by
    intro k s
    induction k with
    | zero => simp
    | succ k ih =>
      intro r h a ha
      have h' := h3 s r ((dvd_pow_self _ k.succ_ne_zero).trans h)
      choose! r' hr' using h'
      have : ∑ a ∈ s, algebraMap O O' (r a) * b a =
          algebraMap O O' ϖ * ∑ a ∈ s, algebraMap O O' (r' a) * b a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hr' a ha, map_mul, mul_assoc]
      rw [this, pow_succ', mul_dvd_mul_iff_left h0] at h
      rw [hr' a ha, pow_succ']
      exact mul_dvd_mul_left _ (ih r' h a ha)
  refine ⟨_, b, fun d hd c => ?_, fun d hd s r h a ha => ?_⟩
  · obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hϖ
    obtain ⟨n, hn, c', rfl⟩ := h2 k c
    obtain ⟨r, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hn
    refine ⟨r.support, r, algebraMap O O' (↑u⁻¹) * c', ?_⟩
    rw [← mul_assoc, ← map_mul, mul_comm (u : O), mul_assoc, Units.mul_inv, mul_one, map_pow]
    simp only [Finsupp.sum, Algebra.smul_def]
  · obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hϖ
    rw [Units.mul_left_dvd]
    refine h4 k s r (dvd_trans ?_ h) a ha
    rw [map_mul, map_pow]
    exact dvd_mul_left _ _
end GlobalTheory.SelmerFlat
