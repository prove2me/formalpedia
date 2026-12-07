-- Prove2me | solution 1 for SmolenskyAC.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:38:18.69937+00:00
-- url     : https://prove2.me/submissions/37a02984-782c-4cd7-9666-0a581383c3f9

import Mathlib
import Definitions.hex_43.hex_15.Def_SmolenskyAC_CubeAlgebra

set_option autoImplicit false

namespace SmolenskyAC

open MvPolynomial

variable (F : Type*) [Field F] (n : ℕ)

lemma toF_sq (b : Bool) : (toF b : F) ^ 2 = toF b := by
  cases b <;> simp [toF]

/-- Evaluating `aeval cubeVar` at a point is evaluating the polynomial there. -/
lemma aeval_cube_apply (P : MvPolynomial (Fin n) F) (y : Cube n) :
    (MvPolynomial.aeval (R := F) (cubeVar F n) P) y = MvPolynomial.eval (fun i => toF (y i)) P := by
  have := congrArg (fun φ : MvPolynomial (Fin n) F →ₐ[F] F => φ P)
    (MvPolynomial.comp_aeval (R := F) (cubeVar F n) (Pi.evalAlgHom F (fun _ : Cube n => F) y))
  simpa [cubeVar, MvPolynomial.coe_aeval_eq_eval] using this

/-- The multilinear indicator polynomial of a point of the cube. -/
noncomputable def cubeInd (x : Cube n) : MvPolynomial (Fin n) F :=
  ∏ i, (if x i then X i else 1 - X i)

lemma eval_cubeInd (x y : Cube n) :
    MvPolynomial.eval (fun i => toF (y i)) (cubeInd F n x) = if x = y then 1 else 0 := by
  unfold cubeInd
  rw [map_prod]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    cases hx : x i <;> simp [toF, hx]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; exact hxy (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [toF]

lemma cubeInd_mem (x : Cube n) : cubeInd F n x ∈ restrictDegree (Fin n) F 1 := by
  classical
  rw [mem_restrictDegree_iff_sup]
  intro j
  have hdeg : degrees (cubeInd F n x) ≤ ∑ i : Fin n, ({i} : Multiset (Fin n)) := by
    unfold cubeInd
    refine degrees_prod_le.trans <| Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact degrees_X' i
    · refine degrees_sub_le.trans ?_
      rw [degrees_one, Multiset.zero_union]
      exact degrees_X' i
  refine le_trans (Multiset.count_le_of_le _ hdeg) (le_of_eq ?_)
  rw [Multiset.count_sum', Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Multiset.count_singleton, hb.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma exists_multilinear (f : Cube n → F) :
    ∃ P ∈ restrictDegree (Fin n) F 1, MvPolynomial.aeval (R := F) (cubeVar F n) P = f := by
  classical
  refine ⟨∑ x : Cube n, C (f x) * cubeInd F n x, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun x _ => ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (cubeInd_mem F n x)
  · funext y
    rw [aeval_cube_apply]
    simp only [map_sum, map_mul, eval_C, eval_cubeInd]
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ y) h

lemma rank_restrictDegree_one :
    Module.rank F (restrictDegree (Fin n) F 1) = Fintype.card (Cube n) := by
  classical
  calc
    Module.rank F (restrictDegree (Fin n) F 1) =
        Module.rank F (↥{ s : Fin n →₀ ℕ | ∀ i : Fin n, s i ≤ 1 } →₀ F) :=
      LinearEquiv.rank_eq
        (AddMonoidAlgebra.supportedEquivFinsupp { s : Fin n →₀ ℕ | ∀ i : Fin n, s i ≤ 1 })
    _ = Cardinal.lift (Cardinal.mk { s : Fin n →₀ ℕ | ∀ i : Fin n, s i ≤ 1 }) := by
      rw [rank_finsupp_self]
    _ = Cardinal.lift (Cardinal.mk (Cube n)) := by
      congr 1
      calc Cardinal.mk { s : Fin n →₀ ℕ | ∀ i : Fin n, s i ≤ 1 }
          = Cardinal.mk { s : Fin n → ℕ | ∀ i : Fin n, s i < 2 } := by
            refine Quotient.sound ⟨Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun f => ?_⟩
            refine forall_congr' fun i => ?_
            show f i ≤ 1 ↔ f i < 2
            omega
        _ = Cardinal.mk (Fin n → { k // k < 2 }) :=
          (@Equiv.subtypePiEquivPi (Fin n) (fun _ => ℕ) fun _ k => k < 2).cardinal_eq
        _ = Cardinal.mk (Fin n → Fin 2) :=
          (Equiv.arrowCongr (Equiv.refl (Fin n)) Fin.equivSubtype.symm).cardinal_eq
        _ = Cardinal.mk (Cube n) :=
          (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv).cardinal_eq
    _ = Fintype.card (Cube n) := by rw [Cardinal.mk_fintype, Cardinal.lift_natCast]

instance : FiniteDimensional F (restrictDegree (Fin n) F 1) := by
  rw [FiniteDimensional, ← IsNoetherian.iff_fg, IsNoetherian.iff_rank_lt_aleph0]
  rw [rank_restrictDegree_one]
  exact Cardinal.natCast_lt_aleph0

/-- Evaluation restricted to multilinear polynomials. -/
noncomputable def evalML : restrictDegree (Fin n) F 1 →ₗ[F] (Cube n → F) :=
  (MvPolynomial.aeval (R := F) (cubeVar F n)).toLinearMap.comp
    (restrictDegree (Fin n) F 1).subtype

lemma evalML_injective : Function.Injective (evalML F n) := by
  have hsurj : Function.Surjective (evalML F n) := by
    intro f
    obtain ⟨P, hP, hPf⟩ := exists_multilinear F n f
    exact ⟨⟨P, hP⟩, hPf⟩
  have hdim : Module.finrank F (restrictDegree (Fin n) F 1) = Module.finrank F (Cube n → F) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact Module.finrank_eq_of_rank_eq (rank_restrictDegree_one F n)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj

/-- Every polynomial is congruent to a multilinear one modulo `(X_i^2 - X_i)`. -/
lemma exists_reduction (P : MvPolynomial (Fin n) F) :
    ∃ Q ∈ restrictDegree (Fin n) F 1,
      P - Q ∈ Ideal.span (Set.range fun i : Fin n =>
        (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) F)) := by
  classical
  set I := Ideal.span (Set.range fun i : Fin n =>
    (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) F)) with hI
  have hX : ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k →
      Ideal.Quotient.mk I (X i ^ k) = Ideal.Quotient.mk I (X i) := by
    intro i k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simp
      · rw [pow_succ, map_mul, ih hpos, ← map_mul, ← pow_two]
        apply Ideal.Quotient.eq.2
        exact Ideal.subset_span ⟨i, rfl⟩
  let tr : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun s => s.mapRange (fun k => min k 1) (by simp)
  have htr_supp : ∀ s, (tr s).support = s.support := by
    intro s; ext i; simp [tr, Finsupp.mem_support_iff]
  have hmono : ∀ s c, Ideal.Quotient.mk I (monomial s c) = Ideal.Quotient.mk I (monomial (tr s) c) := by
    intro s c
    rw [monomial_eq, monomial_eq, map_mul, map_mul, Finsupp.prod, Finsupp.prod, map_prod, map_prod,
      htr_supp]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hs : 1 ≤ s i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    have ht : tr s i = 1 := by simp [tr]; omega
    rw [ht, pow_one, hX i (s i) hs]
  refine ⟨∑ s ∈ P.support, monomial (tr s) (coeff s P), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun s _ => ?_
    rw [mem_restrictDegree]
    intro s' hs' i
    have := support_monomial_subset hs'
    rw [Finset.mem_singleton] at this
    subst this
    simp [tr]
  · apply Ideal.Quotient.eq.1
    conv_lhs => rw [P.as_sum]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => hmono s (coeff s P)

end SmolenskyAC

open SmolenskyAC in
theorem solution (F : Type*) [Field F] (n : ℕ) :
    Function.Surjective (MvPolynomial.aeval (R := F) (cubeVar F n)) ∧
    RingHom.ker (MvPolynomial.aeval (R := F) (cubeVar F n)) =
      Ideal.span (Set.range fun i : Fin n =>
        (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) F)) ∧
    ∀ f : Cube n → F, ∃! P : MvPolynomial (Fin n) F,
      P ∈ MvPolynomial.restrictDegree (Fin n) F 1 ∧ MvPolynomial.aeval (cubeVar F n) P = f := by
  have hgen : ∀ i : Fin n, MvPolynomial.aeval (R := F) (cubeVar F n)
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0 := by
    intro i
    funext y
    rw [aeval_cube_apply]
    simp [toF_sq]
  have hle : Ideal.span (Set.range fun i : Fin n =>
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) F)) ≤
      RingHom.ker (MvPolynomial.aeval (R := F) (cubeVar F n)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hgen i
  refine ⟨fun f => ?_, le_antisymm (fun P hP => ?_) hle, fun f => ?_⟩
  · obtain ⟨P, -, hP⟩ := exists_multilinear F n f
    exact ⟨P, hP⟩
  · obtain ⟨Q, hQ, hPQ⟩ := exists_reduction F n P
    have hQ0 : MvPolynomial.aeval (R := F) (cubeVar F n) Q = 0 := by
      have h1 := hle hPQ
      rw [RingHom.mem_ker, map_sub] at h1
      rw [RingHom.mem_ker] at hP
      rw [hP, zero_sub, neg_eq_zero] at h1
      exact h1
    have : (⟨Q, hQ⟩ : MvPolynomial.restrictDegree (Fin n) F 1) = 0 := by
      apply evalML_injective F n
      rw [map_zero]
      exact hQ0
    have hQ' : Q = 0 := congrArg Subtype.val this
    rw [hQ', sub_zero] at hPQ
    exact hPQ
  · obtain ⟨P, hP, hPf⟩ := exists_multilinear F n f
    refine ⟨P, ⟨hP, hPf⟩, fun P' ⟨hP', hP'f⟩ => ?_⟩
    have := evalML_injective F n (a₁ := ⟨P', hP'⟩) (a₂ := ⟨P, hP⟩) (by
      show MvPolynomial.aeval (cubeVar F n) P' = MvPolynomial.aeval (cubeVar F n) P
      rw [hP'f, hPf])
    exact congrArg Subtype.val this

#print axioms solution
