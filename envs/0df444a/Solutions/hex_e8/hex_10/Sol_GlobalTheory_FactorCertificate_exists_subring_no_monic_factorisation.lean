-- Prove2me | solution 1 for GlobalTheory.FactorCertificate.exists_subring_no_monic_factorisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:19:12.429264+00:00
-- url     : https://prove2.me/submissions/1b9add0f-2ad9-42f7-93fc-a609bf735c30

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
import Theorems.hex_44.hex_b7.Thm_GlobalTheory_FactorCertificate_one_mem_span
import Theorems.hex_2a.hex_05.Thm_GlobalTheory_FactorCertificate_descend
import Theorems.hex_d5.hex_6c.Thm_GlobalTheory_FactorCertificate_false_of_one_mem
import Theorems.hex_9b.hex_bf.Thm_GlobalTheory_MonicFactorDegree_monic_factor_coeff_natDegree_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate
namespace GlobalTheory.FactorCertificate
theorem _root_.solution {F : Type} [Field F] [IsAlgClosed F]
    (Φ : Polynomial (Polynomial F)) (hm : Φ.Monic) (hΦ : Irreducible Φ) :
    ∃ s : Finset F, ∃ Ψ : Polynomial (Polynomial (Subring.closure (s : Set F))),
      Ψ.map (Polynomial.mapRingHom (Subring.closure (s : Set F)).subtype) = Φ ∧
      ∀ (k : Type) [Field k] (φ : Subring.closure (s : Set F) →+* k)
        (A B : Polynomial (Polynomial k)), A.Monic → B.Monic →
        A * B = Ψ.map (Polynomial.mapRingHom φ) → A.natDegree = 0 ∨ B.natDegree = 0 := by
  classical
  set d := Φ.natDegree with hd
  set D := Φ.support.sup fun i => (Φ.coeff i).natDegree with hD
  have hDle : ∀ i, (Φ.coeff i).natDegree ≤ D := fun i => by
    by_cases hi : i ∈ Φ.support
    · exact Finset.le_sup (f := fun i => (Φ.coeff i).natDegree) hi
    · rw [notMem_support_iff.1 hi]; simp
  have hex : ∀ p : ℕ × ℕ, ∃ s : Finset F, p.1 ≠ 0 → p.2 ≠ 0 → ∀ R : Subring F, (s : Set F) ⊆ R →
      ∀ Ψ : R[X][X], Ψ.map (mapRingHom R.subtype) = Φ →
      (1 : MvPolynomial (Unk p.1 p.2 (d * D)) R) ∈
        Ideal.span (Set.range (eqn Ψ p.1 p.2 (d * D))) := by
    intro p
    by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
    · obtain ⟨s, hs⟩ := descend Φ _ _ _ (one_mem_span Φ hΦ p.1 p.2 (d * D) h.1 h.2)
      exact ⟨s, fun _ _ => hs⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose s₀ hs₀ using hex
  let s : Finset F := (Φ.support.biUnion fun i => (Φ.coeff i).coeffs) ∪
    (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).biUnion s₀
  set R := Subring.closure (s : Set F) with hR
  have hinj : Function.Injective (mapRingHom R.subtype) :=
    Polynomial.map_injective _ Subtype.val_injective
  have hlift : Φ ∈ lifts (mapRingHom R.subtype) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    have : Φ.coeff i ∈ lifts R.subtype := by
      rw [lifts_iff_coeff_lifts]
      intro j
      by_cases h0 : (Φ.coeff i).coeff j = 0
      · exact ⟨0, by simp [h0]⟩
      · refine ⟨⟨_, Subring.subset_closure ?_⟩, rfl⟩
        have hi : i ∈ Φ.support := mem_support_iff.2 fun h => h0 (by rw [h, coeff_zero])
        exact Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨i, hi, coeff_mem_coeffs h0⟩))
    exact this
  obtain ⟨Ψ, hΨ⟩ := hlift
  replace hΨ : Ψ.map (mapRingHom R.subtype) = Φ := hΨ
  refine ⟨s, Ψ, hΨ, fun k _ φ A B hA hB hAB => ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  have hΨm : Ψ.Monic := monic_of_injective hinj (hΨ ▸ hm)
  have hΨd : Ψ.natDegree = d := by
    rw [hd, ← hΨ, natDegree_map_eq_of_injective hinj]
  have hφd : (Ψ.map (mapRingHom φ)).natDegree = d := by
    rw [hΨm.natDegree_map, hΨd]
  have hφD : ∀ i, ((Ψ.map (mapRingHom φ)).coeff i).natDegree ≤ D := fun i => by
    rw [coeff_map, coe_mapRingHom]
    refine natDegree_map_le.trans (le_trans (le_of_eq ?_) (hDle i))
    rw [← hΨ, coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective Subtype.val_injective]
  have hsum : A.natDegree + B.natDegree = d := by
    rw [← hA.natDegree_mul hB, hAB, hφd]
  have hsub : (s₀ (A.natDegree, B.natDegree) : Set F) ⊆ R := fun y hy =>
    Subring.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨_, Finset.mem_product.2
        ⟨Finset.mem_range.2 (by simp only; omega), Finset.mem_range.2 (by simp only; omega)⟩, hy⟩)))
  refine false_of_one_mem Ψ _ _ _ (hs₀ (A.natDegree, B.natDegree) hcon.1 hcon.2 R hsub Ψ hΨ)
    φ A B hA hB rfl rfl ?_ ?_ hAB
  · rw [← hφd]
    exact GlobalTheory.MonicFactorDegree.monic_factor_coeff_natDegree_le _ A B D (hΨm.map _) hA hB
      hAB.symm hφD
  · rw [← hφd]
    exact GlobalTheory.MonicFactorDegree.monic_factor_coeff_natDegree_le _ B A D (hΨm.map _) hB hA
      (by rw [mul_comm, hAB]) hφD
end GlobalTheory.FactorCertificate
