-- Prove2me | solution 1 for GlobalTheory.TwistDet.mem_span_of_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:10:11.132142+00:00
-- url     : https://prove2.me/submissions/dd244083-c785-4938-bae6-460aca0240d0

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Theorems.hex_04.hex_3e.Thm_GlobalTheory_TwistDet_nonempty_monomialOrder
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.MainNotions.IntegralHeckeForms Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
open MvPolynomial MonomialOrder
namespace GlobalTheory.TwistDet
theorem _root_.solution {O O' : Type} [CommRing O] [CommRing O'] [IsDomain O'] [Algebra O O']
    (hinj : Function.Injective (algebraMap O O')) {n R : ℕ} (hn : 0 < n) {ζ : O'} (hζ : IsPrimitiveRoot ζ n)
    (h : MvPolynomial (Fin R ⊕ Fin R) O)
    (hh : ∀ u : Fin R ⊕ Fin R → O'ˣ, (∀ q, u q ^ n = 1) → (∀ a, u (.inr a) = 1) →
      aeval (fun q => (u q : O') - 1) h = 0) :
    h ∈ Ideal.span (Set.range (fun i : Fin R => (X (Sum.inr i) : MvPolynomial (Fin R ⊕ Fin R) O)) ∪
      Set.range (fun i : Fin R => (1 + X (Sum.inl i)) ^ n - 1)) := by
  classical
  have : IsDomain O := hinj.isDomain
  obtain ⟨m⟩ := nonempty_monomialOrder (Fin R ⊕ Fin R)
  let b : Fin R ⊕ Fin R → MvPolynomial (Fin R ⊕ Fin R) O :=
    Sum.elim (fun i => (1 + X (Sum.inl i)) ^ n - 1) (fun i => X (Sum.inr i))
  let e : Fin R ⊕ Fin R → ℕ := Sum.elim (fun _ => n) (fun _ => 1)
  have hb : ∀ q, m.Monic (b q) ∧ m.degree (b q) = Finsupp.single q (e q) := by
    rintro (i | i)
    · have e1 : (1 + X (Sum.inl i) : MvPolynomial (Fin R ⊕ Fin R) O) = X (Sum.inl i) - C (-1) := by
        simp [add_comm]
      have d1 : m.degree ((1 + X (Sum.inl i) : MvPolynomial (Fin R ⊕ Fin R) O) ^ n) = Finsupp.single (.inl i) n := by
        rw [m.degree_pow, e1, m.degree_X_sub_C]; simp
      have m1 : m.Monic ((1 + X (Sum.inl i) : MvPolynomial (Fin R ⊕ Fin R) O) ^ n) := by
        rw [e1]; exact (m.monic_X_sub_C _ _).pow
      have hlt : m.degree (C (-1) : MvPolynomial (Fin R ⊕ Fin R) O) ≺[m]
          m.degree ((1 + X (Sum.inl i) : MvPolynomial (Fin R ⊕ Fin R) O) ^ n) := by
        rw [d1, m.degree_C, map_zero]
        refine lt_of_le_of_ne bot_le fun h0 => hn.ne' ?_
        have := (map_eq_zero_iff _ m.toSyn.injective).1 h0.symm
        simpa using this
      have e2 : b (.inl i) = (1 + X (Sum.inl i)) ^ n + C (-1) := by simp [b, sub_eq_add_neg]
      rw [e2]
      exact ⟨m1.add_of_lt hlt, (m.degree_add_of_lt hlt).trans d1⟩
    · exact ⟨m.leadingCoeff_X, m.degree_X⟩
  obtain ⟨g, r, hf, -, hr⟩ := m.div (b := b) (fun q => by rw [(hb q).1.leadingCoeff_eq_one]; exact isUnit_one) h
  have hbI : ∀ q, b q ∈ Ideal.span (Set.range (fun i : Fin R => (X (Sum.inr i) : MvPolynomial (Fin R ⊕ Fin R) O)) ∪
      Set.range (fun i : Fin R => (1 + X (Sum.inl i)) ^ n - 1)) := by
    rintro (i | i)
    · exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  suffices r = 0 by
    rw [hf, this, add_zero, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ (hbI q)
  apply map_injective _ hinj
  rw [map_zero]
  let S : Fin R ⊕ Fin R → Finset O' :=
    Sum.elim (fun _ => (Polynomial.nthRootsFinset n (1 : O')).image (· - 1)) (fun _ => {0})
  have hS : ∀ q, (S q).card = e q := by
    rintro (i | i)
    · exact (Finset.card_image_of_injective _ sub_left_injective).trans hζ.card_nthRootsFinset
    · rfl
  have he : ∀ q, 0 < e q := by rintro (i | i); exacts [hn, one_pos]
  apply eq_zero_of_eval_zero_at_prod_finset _ S
  · intro q
    rw [hS, degreeOf_lt_iff (he q)]
    intro c hc
    have := hr c (support_map_subset _ _ hc) q
    rw [(hb q).2, Finsupp.single_le_iff] at this
    omega
  · intro x hx
    have hx1 : ∀ q, (x q + 1) ^ n = 1 := by
      rintro (i | i)
      · obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (hx (.inl i))
        rw [← hxy, sub_add_cancel]
        exact (Polynomial.mem_nthRootsFinset hn _).1 hy
      · rw [Finset.mem_singleton.1 (hx (.inr i))]; simp
    let u : Fin R ⊕ Fin R → O'ˣ := fun q => Units.ofPowEqOne _ n (hx1 q) hn.ne'
    have hu : (fun q => (u q : O') - 1) = x := by ext q; simp [u]
    have h0 := hh u (fun q => Units.ext (by simpa [u] using hx1 q))
      (fun a => Units.ext (by simpa [u] using Finset.mem_singleton.1 (hx (.inr a))))
    rw [hu, hf, map_add, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_zero, zero_add] at h0
    · rw [eval_map, ← aeval_def, h0]
    · rintro (i | i) _
      · have := hx1 (.inl i)
        simp [b, add_comm (1 : O'), this]
      · simp [b, Finset.mem_singleton.1 (hx (.inr i))]
end GlobalTheory.TwistDet
