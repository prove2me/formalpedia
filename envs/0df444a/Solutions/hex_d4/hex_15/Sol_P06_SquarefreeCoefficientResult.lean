-- Prove2me | solution 1 for P06_SquarefreeCoefficientResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T14:23:17.351686+00:00
-- url     : https://prove2.me/submissions/0231737a-5cab-4bdf-b1cd-f19579a6711b

import Definitions.hex_c7.hex_1f.Def_P06_SquarefreeCoefficientResultDefinition
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace SquarefreeCoefficientProof

open P06SquarefreeCoefficient

variable {R : Type} [CommRing R]

def fiberCount {n : Nat} (f : Fin n → Fin n) (j : Fin n) : Nat :=
  (Finset.univ.filter fun i : Fin n => f i = j).card

def multiplicityIndex {n : Nat} (f : Fin n → Fin n) : Fin n →₀ Nat :=
  Finsupp.indicator Finset.univ (fun j _ => fiberCount f j)

theorem multiplicityIndex_eq_full_iff_bijective {n : Nat} (f : Fin n → Fin n) :
    multiplicityIndex f = fullMultiIndex n ↔ Function.Bijective f := by
  classical
  constructor
  · intro h
    have hcount : ∀ j, fiberCount f j = 1 := by
      intro j
      have hj := (Finsupp.ext_iff.mp h) j
      simpa [multiplicityIndex, fullMultiIndex] using hj
    constructor
    · intro a b hab
      have hcard := hcount (f a)
      have hfa : a ∈ Finset.univ.filter (fun i : Fin n => f i = f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hfb : b ∈ Finset.univ.filter (fun i : Fin n => f i = f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
      have hsingle := Finset.card_eq_one.mp hcard
      rcases hsingle with ⟨x, hx⟩
      rw [hx] at hfa hfb
      exact (Finset.mem_singleton.mp hfa).trans (Finset.mem_singleton.mp hfb).symm
    · intro j
      have hpos : 0 < (Finset.univ.filter fun i : Fin n => f i = j).card := by
        change 0 < fiberCount f j
        rw [hcount j]
        decide
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · intro hbij
    ext j
    obtain ⟨i, hi⟩ := hbij.2 j
    have hfilter : Finset.univ.filter (fun k : Fin n => f k = j) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact hbij.1 (h.trans hi.symm)
      · intro h
        subst k
        exact hi
    simp [multiplicityIndex, fullMultiIndex, fiberCount, hfilter]

lemma product_variables_eq_monomial {n : Nat} (f : Fin n → Fin n) :
    (∏ i : Fin n, MvPolynomial.X (f i) : Poly (R := R) n) =
      MvPolynomial.monomial (multiplicityIndex f) 1 := by
  classical
  calc
    (∏ i : Fin n, MvPolynomial.X (f i) : Poly (R := R) n) =
        ∏ j : Fin n, ∏ i ∈ Finset.univ.filter (fun i : Fin n => f i = j),
          MvPolynomial.X j := by
            symm
            exact Finset.prod_fiberwise' Finset.univ f (fun j => MvPolynomial.X j)
    _ = ∏ j ∈ Finset.univ, MvPolynomial.X j ^ fiberCount f j := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [fiberCount, Finset.prod_const]
    _ = MvPolynomial.monomial (multiplicityIndex f) 1 := by
          rw [MvPolynomial.prod_X_pow]
          rfl

lemma coeff_selected_product {n : Nat} (A : SqMatrix (R := R) n) (f : Fin n → Fin n) :
    MvPolynomial.coeff (fullMultiIndex n)
        (∏ i : Fin n, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i) : Poly (R := R) n) =
      if Function.Bijective f then ∏ i : Fin n, A i (f i) else 0 := by
  classical
  have hprod :
      (∏ i : Fin n, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i) : Poly (R := R) n) =
        MvPolynomial.C (∏ i : Fin n, A i (f i)) *
          MvPolynomial.monomial (multiplicityIndex f) 1 := by
    rw [Finset.prod_mul_distrib, ← map_prod, product_variables_eq_monomial]
  rw [hprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  change (∏ i : Fin n, A i (f i)) *
      (if multiplicityIndex f = fullMultiIndex n then 1 else 0) =
    if Function.Bijective f then ∏ i : Fin n, A i (f i) else 0
  have hiff := multiplicityIndex_eq_full_iff_bijective f
  by_cases hidx : multiplicityIndex f = fullMultiIndex n
  · have hbij := hiff.mp hidx
    rw [if_pos hidx, if_pos hbij, mul_one]
  · have hnot : ¬ Function.Bijective f := fun hf => hidx (hiff.mpr hf)
    rw [if_neg hidx, if_neg hnot, mul_zero]

def bijectiveFunctionsEquivPerm {n : Nat} :
    {f : Fin n → Fin n // Function.Bijective f} ≃ Equiv.Perm (Fin n) where
  toFun f := (Equiv.ofBijective f.1 f.2).symm
  invFun σ := ⟨σ.symm, σ.symm.bijective⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    simp
  right_inv σ := by
    apply Equiv.ext
    intro i
    simp

theorem coeff_rowLinearProduct_eq_permanent {n : Nat} (A : SqMatrix (R := R) n) :
    MvPolynomial.coeff (fullMultiIndex n) (rowLinearProduct A) = A.permanent := by
  classical
  unfold rowLinearProduct rowLinearForm
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  calc
    (∑ f : Fin n → Fin n,
      MvPolynomial.coeff (fullMultiIndex n)
        (∏ i : Fin n, MvPolynomial.C (A i (f i)) * MvPolynomial.X (f i))) =
      ∑ f : Fin n → Fin n,
        if Function.Bijective f then ∏ i : Fin n, A i (f i) else 0 := by
          apply Finset.sum_congr rfl
          intro f hf
          exact coeff_selected_product A f
    _ = ∑ f : {f : Fin n → Fin n // Function.Bijective f},
        ∏ i : Fin n, A i (f.1 i) := by
          calc
            _ = ∑ f ∈ Finset.univ with Function.Bijective f,
                ∏ i : Fin n, A i (f i) := by rw [← Finset.sum_filter]
            _ = ∑ f : {f : Fin n → Fin n // Function.Bijective f},
                ∏ i : Fin n, A i (f.1 i) := by
                  rw [← Finset.subtype_univ]
                  symm
                  exact Finset.sum_subtype_eq_sum_filter
                    (s := Finset.univ)
                    (f := fun f : Fin n → Fin n => ∏ i : Fin n, A i (f i))
    _ = A.permanent := by
          unfold Matrix.permanent
          exact Fintype.sum_equiv bijectiveFunctionsEquivPerm
            (fun f : {f : Fin n → Fin n // Function.Bijective f} =>
              ∏ i : Fin n, A i (f.1 i))
            (fun σ : Equiv.Perm (Fin n) => ∏ i : Fin n, A (σ i) i)
            (by
              intro f
              let σ := bijectiveFunctionsEquivPerm f
              have hs : σ.symm = f.1 := by
                ext i
                rfl
              simpa [σ, hs] using
                (Equiv.prod_comp σ (fun i : Fin n => A i (σ.symm i))).symm)

theorem add_square_charTwo (hchar : ∀ a : R, a + a = 0) (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have hring : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
  rw [hring, hchar (a * b)]
  simp

theorem sum_square_charTwo {ι : Type} (hchar : ∀ a : R, a + a = 0)
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_square_charTwo hchar]
      rw [ih]

theorem perm_sign_smul_eq {n : Nat} (hchar : ∀ a : R, a + a = 0)
    (σ : Equiv.Perm (Fin n)) (a : R) : Equiv.Perm.sign σ • a = a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]
    simp
  · have hneg : -a = a := by
      calc
        -a = -a + (a + a) := by rw [hchar a]; simp
        _ = a := by ring
    rw [h]
    simp [hneg]

theorem coeff_rowLinearProduct_squareMatrix_eq_det_sq {n : Nat}
    (hchar : ∀ a : R, a + a = 0) (W : SqMatrix (R := R) n) :
    MvPolynomial.coeff (fullMultiIndex n)
        (rowLinearProduct (fun i j : Fin n => W i j ^ 2)) = W.det ^ 2 := by
  classical
  let A : SqMatrix (R := R) n := fun i j => W i j ^ 2
  rw [coeff_rowLinearProduct_eq_permanent A]
  have hdet : W.det = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, W (σ i) i := by
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ hσ
    exact perm_sign_smul_eq hchar σ _
  calc
    A.permanent = ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n, (W (σ i) i) ^ 2 := by
      unfold Matrix.permanent A
      apply Finset.sum_congr rfl
      intro σ hσ
      simp [Finset.prod_pow]
    _ = ∑ σ : Equiv.Perm (Fin n), (∏ i : Fin n, W (σ i) i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [Finset.prod_pow]
    _ = (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, W (σ i) i) ^ 2 := by
      symm
      exact sum_square_charTwo hchar
        (Finset.univ : Finset (Equiv.Perm (Fin n)))
        (fun σ : Equiv.Perm (Fin n) => ∏ i : Fin n, W (σ i) i)
    _ = W.det ^ 2 := by rw [← hdet]

end SquarefreeCoefficientProof

/-- Both the general coefficient/permanent identity and the characteristic-two
square-matrix determinant coefficient identity. -/
theorem solution {R : Type} [CommRing R] {n : Nat}
    (A W : P06SquarefreeCoefficient.SqMatrix R n) :
    P06_SquarefreeCoefficientResultDefinition R n A W := by
  constructor
  · exact SquarefreeCoefficientProof.coeff_rowLinearProduct_eq_permanent A
  · intro hchar
    exact SquarefreeCoefficientProof.coeff_rowLinearProduct_squareMatrix_eq_det_sq hchar W

example {R : Type} [CommRing R]
    (A W : Matrix (Fin 0) (Fin 0) R) :
    P06_SquarefreeCoefficientResultDefinition R 0 A W := solution A W

example {R : Type} [CommRing R]
    (A W : Matrix (Fin 1) (Fin 1) R) :
    P06_SquarefreeCoefficientResultDefinition R 1 A W := solution A W

example {R : Type} [CommRing R]
    (A W : Matrix (Fin 2) (Fin 2) R) :
    P06_SquarefreeCoefficientResultDefinition R 2 A W := solution A W

#print axioms solution
