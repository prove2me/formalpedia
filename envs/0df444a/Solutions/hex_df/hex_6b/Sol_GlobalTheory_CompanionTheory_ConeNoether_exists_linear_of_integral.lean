-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeNoether.exists_linear_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:04:20.871032+00:00
-- url     : https://prove2.me/submissions/9514ab6f-ff56-47ac-9be8-2c66239c5d8d

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
import Theorems.hex_d1.hex_2d.Thm_GlobalTheory_CompanionTheory_ConeNoether_isIntegral_of_homogeneous_relation
import Theorems.hex_86.hex_97.Thm_GlobalTheory_CompanionTheory_ConeNoether_exists_homogeneous_relation
import Theorems.hex_00.hex_23.Thm_GlobalTheory_CompanionTheory_ConeNoether_isIntegral_trans_subalgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeNoether
namespace GlobalTheory.CompanionTheory.ConeNoether
theorem _root_.solution {K σ : Type} [Field K] [Infinite K]
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ f ∈ I, ∀ n : ℕ, homogeneousComponent n f ∈ I)
    (hne : I ≠ ⊤) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (l : ι → MvPolynomial σ K), Fintype.card ι = n →
      (∀ i, (l i).IsHomogeneous 1) →
      (∀ s : MvPolynomial σ K ⧸ I,
        IsIntegral (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (l i))) s) →
      ∃ (m : ℕ) (y : Fin m → MvPolynomial σ K), (∀ i, (y i).IsHomogeneous 1) ∧
        AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (y i)) ∧
        ∀ s : MvPolynomial σ K ⧸ I,
          IsIntegral (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (y i))) s := by
  classical
  have hnt : Nontrivial (MvPolynomial σ K ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  have done : ∀ (ι : Type) [Fintype ι] (l : ι → MvPolynomial σ K),
      (∀ i, (l i).IsHomogeneous 1) →
      (∀ s : MvPolynomial σ K ⧸ I,
        IsIntegral (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (l i))) s) →
      AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (l i)) →
      ∃ (m : ℕ) (y : Fin m → MvPolynomial σ K), (∀ i, (y i).IsHomogeneous 1) ∧
        AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (y i)) ∧
        ∀ s : MvPolynomial σ K ⧸ I,
          IsIntegral (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (y i))) s := by
    intro ι _ l hl hs hind
    let e := Fintype.equivFin ι
    refine ⟨_, fun i => l (e.symm i), fun i => hl _, hind.comp _ e.symm.injective, ?_⟩
    have hr : (Set.range fun i => Ideal.Quotient.mk I (l (e.symm i))) =
        Set.range fun i => Ideal.Quotient.mk I (l i) :=
      e.symm.surjective.range_comp fun i => Ideal.Quotient.mk I (l i)
    rw [hr]
    exact hs
  induction n with
  | zero =>
    intro ι _ l hc hl hs
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hc
    exact done ι l hl hs (algebraicIndependent_empty_type_iff.2 (algebraMap K _).injective)
  | succ n ih =>
    intro ι _ l hc hl hs
    by_cases hind : AlgebraicIndependent K fun i => Ideal.Quotient.mk I (l i)
    · exact done ι l hl hs hind
    obtain ⟨d, F, hF0, hFd, hFI⟩ := exists_homogeneous_relation I hI l hl hind
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := this
    have hGd : (X j * F).IsHomogeneous (1 + d) := (isHomogeneous_X K j).mul hFd
    have hG0 : (X j * F : MvPolynomial ι K) ≠ 0 := mul_ne_zero (X_ne_zero j) hF0
    obtain ⟨a, ha⟩ : ∃ a : ι → K, eval a (X j * F) ≠ 0 := by
      by_contra hc'
      push_neg at hc'
      exact hG0 (MvPolynomial.funext fun x => by simpa using hc' x)
    have haj : a j ≠ 0 := fun h0 => ha (by simp [h0])
    have hGI : aeval l (X j * F) ∈ I := by
      rw [map_mul]
      exact I.mul_mem_left _ hFI
    let u : MvPolynomial σ K := C (a j)⁻¹ * l j
    let v : ι → MvPolynomial σ K := fun i => l i - C (a i) * u
    have hvj : v j = 0 := by
      simp only [v, u]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ haj, C_1, one_mul, sub_self]
    have hvh : ∀ i, (v i).IsHomogeneous 1 := fun i =>
      (hl i).sub (((hl j).C_mul _).C_mul _)
    let R := Algebra.adjoin K (Set.range fun i : {i // i ≠ j} => Ideal.Quotient.mk I (v i.1))
    have hmem : ∀ i, Ideal.Quotient.mk I (v i) ∈ R := fun i => by
      by_cases h : i = j
      · subst h
        rw [hvj, map_zero]
        exact zero_mem _
      · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
    have hdec : ∀ i, Ideal.Quotient.mk I (v i) +
        algebraMap K (MvPolynomial σ K ⧸ I) (a i) * Ideal.Quotient.mk I u =
        Ideal.Quotient.mk I (l i) := fun i => by
      have : algebraMap K (MvPolynomial σ K ⧸ I) (a i) = Ideal.Quotient.mk I (C (a i)) := rfl
      rw [this, ← map_mul, ← map_add]
      simp only [v, sub_add_cancel]
    have hu : IsIntegral R (Ideal.Quotient.mk I u) := by
      refine isIntegral_of_homogeneous_relation (X j * F) hGd a ha
        (fun i => (⟨_, hmem i⟩ : R)) _ ?_
      have h1 : (fun i => algebraMap R (MvPolynomial σ K ⧸ I) ⟨_, hmem i⟩ +
          algebraMap K (MvPolynomial σ K ⧸ I) (a i) * Ideal.Quotient.mk I u) =
          fun i => Ideal.Quotient.mkₐ K I (l i) := by
        funext i
        exact hdec i
      rw [h1, ← comp_aeval_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hGI
    have hA : ∀ x ∈ Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (l i)),
        IsIntegral R x := by
      have hle : Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (l i)) ≤
          (integralClosure R (MvPolynomial σ K ⧸ I)).restrictScalars K := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, rfl⟩
        change IsIntegral R _
        simp only []
        rw [← hdec i]
        refine IsIntegral.add ?_ (IsIntegral.mul ?_ hu)
        · exact isIntegral_algebraMap (x := (⟨_, hmem i⟩ : R))
        · rw [IsScalarTower.algebraMap_apply K R]
          exact isIntegral_algebraMap
      exact fun x hx => hle hx
    refine ih {i // i ≠ j} (fun i => v i.1) ?_ (fun i => hvh _) fun s =>
      isIntegral_trans_subalgebra _ R hA s (hs s)
    simp [Fintype.card_subtype_compl, hc]
end GlobalTheory.CompanionTheory.ConeNoether
