-- Prove2me | solution 1 for GlobalTheory.PicDiv.specialise_generic_solution_hasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:43:26.314521+00:00
-- url     : https://prove2.me/submissions/dc38cabd-6e5e-4e54-b7c0-97decd204834

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Definitions.hex_13.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionEmbedding
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeCountGenerates
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupNthPowerOfCodimOneMod
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalBoundedIn
import Definitions.hex_3e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetsMemSubalgebraOfFiniteType
import Definitions.hex_9f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CcSubst
import Definitions.hex_77.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebra
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibnizStatement
import Definitions.hex_ed.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseJetVanishingMemPowStatement
import Definitions.hex_0d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOneStatement
import Definitions.hex_43.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableNormalisationReducedFibresStatement
import Definitions.hex_49.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosed
import Theorems.hex_c3.hex_c4.Thm_GlobalTheory_PicDiv_GenericSpecialHasse_ext_unit_ne
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_PicDiv_GenericSpecialHasse_lin_eq_of_zero_iff
import Theorems.hex_e5.hex_d4.Thm_GlobalTheory_DedekindCodimG_dedekind_finiteType_codim
import Theorems.hex_af.hex_83.Thm_GlobalTheory_PicDiv_jets_mem_subalgebra_of_finiteType
import Theorems.hex_4a.hex_5c.Thm_GlobalTheory_T_exists_maximal_mem_pow_of_hasse_vanishing
import Theorems.hex_f5.hex_31.Thm_GlobalTheory_exists_ne_zero_forall_point_extend_subalgebra
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv
namespace GlobalTheory.PicDiv
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (R : Type) [CommRing R] [IsDomain R] [Algebra k R] (N : ℕ) (I : Type) [Fintype I] (V : Submodule k A) (D : Ideal A), 2 ≤ N → (∃ (ξ : A →ₐ[k] R) (Δ : I → ℕ → A →ₗ[k] R) (m : ℕ) (v : Fin m → A) (y : Fin m → R),
  Function.Injective ξ ∧ (∀ i, Δ i 0 1 = 1) ∧ (∀ i, (∀ l, ∀ u w : A, Δ i l (u * w) = ∑ p ∈ Finset.range (l + 1), Δ i p u * Δ i (l - p) w)) ∧ (∀ i, ∃ π : A, Δ i 1 π = 1) ∧
  (∀ j, v j ∈ V) ∧ LinearIndependent k v ∧ (∃ j, IsUnit (y j)) ∧ ∑ j, y j * ξ (v j) = 0 ∧ (∀ i, ∀ l < N, ∑ j, y j * Δ i l (v j) = 0) ∧
  (∀ i i', i ≠ i' → ∃ u : A, IsUnit (Δ i 0 u - Δ i' 0 u)) ∧ (∀ i, ∃ u : A, IsUnit (Δ i 0 u - ξ u)) ∧ (∀ i, ∃ u ∈ D, IsUnit (Δ i 0 u)) ∧ (∃ u ∈ D, IsUnit (ξ u))) → ∃ a : A, a ≠ 0 ∧ ∀ P : Ideal A, P.IsMaximal → a ∉ P → ∃ (Q' : I → Ideal A) (f : A), (∀ i, (Q' i).IsMaximal) ∧ Function.Injective Q' ∧ (∀ i, Q' i ≠ P) ∧ (∀ i, ¬ D ≤ Q' i) ∧ ¬ D ≤ P ∧ f ∈ V ∧ f ≠ 0 ∧ f ∈ P ∧ ∀ i, f ∈ Q' i ^ N := by
  intro k A _ _ _ _ _ _ R _ _ _ N I _ V D hN hex
  classical
  obtain ⟨ξ, Δ, m, v, y, hinj, h01, hleib, hπ, hvV, hli, ⟨j0, hj0⟩, heq0, heqΔ, hsep, hsepξ,
    hD, hDξ⟩ := hex
  have hsep' : ∀ p : I × I, ∃ u : A, p.1 ≠ p.2 → IsUnit (Δ p.1 0 u - Δ p.2 0 u) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun h => absurd hp h⟩
    · obtain ⟨u, hu⟩ := hsep p.1 p.2 hp
      exact ⟨u, fun _ => hu⟩
  choose us hus using hsep'
  choose uξ huξ using hsepξ
  choose uD huDmem huD using hD
  obtain ⟨u0, hu0D, hu0⟩ := hDξ
  choose TJ hTJ using fun i => GlobalTheory.PicDiv.jets_mem_subalgebra_of_finiteType k A R N (Δ i) (h01 i) (hleib i)
  let T : Finset R := Finset.univ.biUnion TJ ∪ Finset.univ.image y ∪
    Finset.univ.image (fun p : I × I => Ring.inverse (Δ p.1 0 (us p) - Δ p.2 0 (us p))) ∪
    Finset.univ.image (fun i => Ring.inverse (Δ i 0 (uξ i) - ξ (uξ i))) ∪
    Finset.univ.image (fun i => Ring.inverse (Δ i 0 (uD i))) ∪
    {Ring.inverse (ξ u0), Ring.inverse (y j0)}
  obtain ⟨a, S, hξS, ha0, hTS, hspec⟩ := GlobalTheory.exists_ne_zero_forall_point_extend_subalgebra k A R ξ hinj T
  refine ⟨a, ha0, ?_⟩
  intro P hPmax haP
  obtain ⟨-, φ, hφ⟩ := (GlobalTheory.DedekindCodimG.dedekind_finiteType_codim k A).2.1 P hPmax
  obtain ⟨ψ, hψ⟩ := hspec φ (fun h => haP ((hφ a).2 h))
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (ψ.toLinearMap.comp
    (LinearEquiv.refl k (Subalgebra.toSubmodule S)).toLinearMap)
  have hLS : ∀ x (hx : x ∈ S), L x = ψ ⟨x, hx⟩ := by
    intro x hx
    exact LinearMap.congr_fun hL ⟨x, hx⟩
  have hone : L 1 = 1 := by rw [hLS 1 S.one_mem]; exact map_one ψ
  have hmul : ∀ x ∈ S, ∀ z ∈ S, L (x * z) = L x * L z := by
    intro x hx z hz
    rw [hLS _ (S.mul_mem hx hz), hLS x hx, hLS z hz, ← map_mul]; rfl
  have hLξ : ∀ u, L (ξ u) = φ u := fun u => by rw [hLS _ (hξS u), hψ]
  have hSΔ : ∀ i l, l < N → ∀ u, Δ i l u ∈ S := fun i =>
    hTJ i S (fun t ht => hTS t (by simp only [T, Finset.mem_union, Finset.mem_biUnion]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, Finset.mem_univ _, ht⟩))))))
  have hy : ∀ j, y j ∈ S := fun j => hTS _ (by simp [T])
  have hN0 : 0 < N := by omega
  have hN1 : 1 < N := by omega
  let Δ' : I → ℕ → A →ₗ[k] k := fun i l => if l < N then L ∘ₗ Δ i l else 0
  have hΔ' : ∀ i l, l < N → ∀ u, Δ' i l u = L (Δ i l u) := by
    intro i l h u; simp [Δ', h]
  have hjet : ∀ i, ∃ Q : Ideal A, Q.IsMaximal ∧ (∀ u, u ∈ Q ↔ Δ' i 0 u = 0) ∧
      ∀ f : A, (∀ l < N, Δ' i l f = 0) → f ∈ Q ^ N := by
    intro i
    apply GlobalTheory.T.exists_maximal_mem_pow_of_hasse_vanishing k A N (Δ' i) hN
    · rw [hΔ' i 0 hN0, h01 i, hone]
    · intro l hl u w
      rw [hΔ' i l hl, hleib i l u w, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p < l + 1 := Finset.mem_range.1 hp
      rw [hmul _ (hSΔ i p (by omega) u) _ (hSΔ i (l - p) (by omega) w),
        hΔ' i p (by omega), hΔ' i (l - p) (by omega)]
    · obtain ⟨π, hπ'⟩ := hπ i
      exact ⟨π, by rw [hΔ' i 1 hN1, hπ', hone]⟩
  choose Q' hQmax hQmem hQpow using hjet
  have hunit : ∀ x ∈ S, IsUnit x → Ring.inverse x ∈ S → L x ≠ 0 :=
    fun x hx hu hi => GenericSpecialHasse.ext_unit_ne S L hone hmul x hx hu hi
  let f : A := ∑ j, L (y j) • v j
  refine ⟨Q', f, hQmax, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro i i' hii'
    by_contra hne
    have hu := hus (i, i') hne
    set u := us (i, i')
    have heqv := GenericSpecialHasse.lin_eq_of_zero_iff (Δ' i 0) (Δ' i' 0)
      (by rw [hΔ' i 0 hN0, h01 i, hone]) (by rw [hΔ' i' 0 hN0, h01 i', hone])
      (fun w => by rw [← hQmem, ← hQmem, hii']) u
    rw [hΔ' i 0 hN0, hΔ' i' 0 hN0] at heqv
    refine hunit _ (S.sub_mem (hSΔ i 0 hN0 u) (hSΔ i' 0 hN0 u)) hu
      (hTS _ (by simp only [T, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, i'), Finset.mem_univ _, rfl⟩))))) ?_
    rw [map_sub, heqv, sub_self]
  · intro i hiP
    have hu := huξ i
    have heqv := GenericSpecialHasse.lin_eq_of_zero_iff (Δ' i 0) φ.toLinearMap
      (by rw [hΔ' i 0 hN0, h01 i, hone]) (map_one φ)
      (fun w => by rw [← hQmem, hiP, hφ]; rfl) (uξ i)
    rw [hΔ' i 0 hN0, AlgHom.toLinearMap_apply, ← hLξ] at heqv
    refine hunit _ (S.sub_mem (hSΔ i 0 hN0 _) (hξS _)) hu
      (hTS _ (by simp only [T, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)))) ?_
    rw [map_sub, heqv, sub_self]
  · intro i hDQ
    have h0 : Δ' i 0 (uD i) = 0 := (hQmem i _).1 (hDQ (huDmem i))
    rw [hΔ' i 0 hN0] at h0
    exact hunit _ (hSΔ i 0 hN0 _) (huD i)
      (hTS _ (by simp only [T, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨i, Finset.mem_univ _, rfl⟩))) h0
  · intro hDP
    have h0 : φ u0 = 0 := (hφ u0).1 (hDP hu0D)
    rw [← hLξ] at h0
    exact hunit _ (hξS _) hu0 (hTS _ (by simp [T])) h0
  · exact Submodule.sum_mem _ fun j _ => V.smul_mem _ (hvV j)
  · intro hf
    have := (Fintype.linearIndependent_iff.1 hli) (fun j => L (y j)) hf j0
    exact hunit _ (hy j0) hj0 (hTS _ (by simp [T])) this
  · apply (hφ f).2
    have : φ f = L (∑ j, y j * ξ (v j)) := by
      simp only [f, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmul _ (hy j) _ (hξS _), hLξ]
    rw [this, heq0, map_zero]
  · intro i
    apply hQpow i
    intro l hl
    have : Δ' i l f = L (∑ j, y j * Δ i l (v j)) := by
      simp only [f, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmul _ (hy j) _ (hSΔ i l hl _), hΔ' i l hl]
    rw [this, heqΔ i l hl, map_zero]
end GlobalTheory.PicDiv
