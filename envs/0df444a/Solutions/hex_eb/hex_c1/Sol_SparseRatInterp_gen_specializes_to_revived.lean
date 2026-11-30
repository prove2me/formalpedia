-- Prove2me | solution 1 for SparseRatInterp.gen_specializes_to_revived
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T13:39:20.041315+00:00
-- url     : https://prove2.me/submissions/88b3e4bb-a6fe-4f60-81d8-560c6a6b5795

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

section -- SparseGeneratorSpecialize


open MvPolynomial
open scoped BigOperators

namespace SparseRatInterp

/-- Fix the KS interpolation node and set the selector variable to one,
leaving only the power parameter as a univariate indeterminate. -/
noncomputable def ksLine {F : Type*} [Field F] {m : ℕ}
    (α : Fin m → F) (j : Fin m) : Fin 4 → Polynomial F :=
  ![Polynomial.X, Polynomial.C (α j), 0, 1]

theorem ksGen_aeval_line {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α)
    (j : Fin m) (k : Fin n) :
    MvPolynomial.aeval (ksLine α j) (ksGen n m q α β k) =
      Polynomial.X ^ (((j : ℕ) + 1) ^ ((k : ℕ) + 1) % q) := by
  classical
  have hnode (i : Fin m) :
      MvPolynomial.aeval (ksLine α j)
        (Polynomial.aeval (X 1 : MvPolynomial (Fin 4) F) (Lagrange.basis Finset.univ α i)) =
        if i = j then 1 else 0 := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (Polynomial.C (α j)) (Lagrange.basis Finset.univ α i) = _
    rw [← Polynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    by_cases hij : i = j
    · subst i
      rw [Lagrange.eval_basis_self hα.injOn (Finset.mem_univ j), map_one, if_pos rfl]
    · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), map_zero, if_neg hij]
  have hzero : ksLine α j 0 = Polynomial.X := rfl
  have hthree : ksLine α j 3 = 1 := rfl
  unfold ksGen
  simp only [map_sum, map_mul, map_add, map_sub, map_one, map_pow,
    MvPolynomial.aeval_X, hthree, sub_self, mul_zero, add_zero, mul_one, hzero, hnode]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg hi, zero_mul]
  · simp

/-- Setting the Shpilka–Volkovich power variable to zero recovers the
four-seed Klivans–Spielman generator. -/
noncomputable def dropSV {F : Type*} [Field F] (j : Fin 6) : MvPolynomial (Fin 4) F :=
  if hj : (j : ℕ) < 4 then X ⟨j.val, hj⟩ else 0

theorem gen_aeval_dropSV {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (k : Fin n) :
    MvPolynomial.aeval (dropSV : Fin 6 → MvPolynomial (Fin 4) F) (gen n m q α β γ k) =
      ksGen n m q α β k := by
  have he : (dropSV : Fin 6 → MvPolynomial (Fin 4) F) ∘
      Fin.castLE (by norm_num : 4 ≤ 6) = X := by
    funext i
    change (if h : (i : ℕ) < 4 then X ⟨i.val, h⟩ else 0) = X i
    rw [dif_pos i.isLt]
  have h4 : (dropSV (F := F) 4 : MvPolynomial (Fin 4) F) = 0 := rfl
  unfold gen
  rw [map_add, MvPolynomial.aeval_rename, he, MvPolynomial.aeval_X_left_apply]
  simp only [svGen, map_mul, MvPolynomial.aeval_X, h4, mul_zero, add_zero]

theorem bind_gen_ne_zero_of_bind_ksGen_ne_zero {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (f : MvPolynomial (Fin n) F)
    (hf : bind₁ (ksGen n m q α β) f ≠ 0) :
    bind₁ (gen n m q α β γ) f ≠ 0 := by
  intro hz
  apply hf
  have hv := congrArg (MvPolynomial.aeval (dropSV : Fin 6 → MvPolynomial (Fin 4) F)) hz
  rw [map_zero, MvPolynomial.aeval_bind₁] at hv
  simpa only [gen_aeval_dropSV, MvPolynomial.bind₁] using hv

end SparseRatInterp

#print axioms SparseRatInterp.ksGen_aeval_line
#print axioms SparseRatInterp.gen_aeval_dropSV
#print axioms SparseRatInterp.bind_gen_ne_zero_of_bind_ksGen_ne_zero

end

section -- SparseRevivalIdentity


open MvPolynomial

namespace SparseRatInterp

/-- Substitute the selected interpolation node for v and subtract the old
coordinate from the free variable u. The first four variables stay as seeds. -/
noncomputable def reviveSeed {F : Type*} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β γ : Fin n → F) (i : Fin n) (j : Fin 6) :
    Polynomial (MvPolynomial (Fin 4) F) :=
  if hj : (j : ℕ) < 4 then Polynomial.C (X ⟨j.val, hj⟩)
  else if j = 4 then Polynomial.X - Polynomial.C (ksGen n m q α β i)
  else Polynomial.C (C (γ i))

/-- Equation (3) as a polynomial specialization, valid over the base field
before passing to the fraction field of the seed ring. -/
theorem gen_aeval_reviveSeed {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (hγ : Function.Injective γ)
    (i k : Fin n) :
    MvPolynomial.aeval (reviveSeed (q := q) α β γ i) (gen n m q α β γ k) =
      revGen n m q α β i k := by
  let v := reviveSeed (q := q) α β γ i
  change MvPolynomial.aeval v _ = _
  have hbase : MvPolynomial.aeval (v ∘ Fin.castLE (by norm_num : 4 ≤ 6)) =
      (Polynomial.CAlgHom : MvPolynomial (Fin 4) F →ₐ[F] Polynomial (MvPolynomial (Fin 4) F)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    change (if h : (j : ℕ) < 4 then Polynomial.C (X ⟨j.val, h⟩) else
      if (Fin.castLE (by norm_num : 4 ≤ 6) j) = 4
        then Polynomial.X - Polynomial.C (ksGen n m q α β i)
        else Polynomial.C (C (γ i))) = Polynomial.C (X j)
    rw [dif_pos j.isLt]
  have hv4 : v 4 = Polynomial.X - Polynomial.C (ksGen n m q α β i) := rfl
  have hv5 : v 5 = algebraMap F (Polynomial (MvPolynomial (Fin 4) F)) (γ i) := rfl
  have hmask :
      MvPolynomial.aeval v
        (Polynomial.aeval (X 5 : MvPolynomial (Fin 6) F) (Lagrange.basis Finset.univ γ k)) =
        if k = i then 1 else 0 := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, hv5,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    by_cases hki : k = i
    · subst k
      rw [Lagrange.eval_basis_self hγ.injOn (Finset.mem_univ i), map_one, if_pos rfl]
    · rw [Lagrange.eval_basis_of_ne hki (Finset.mem_univ i), map_zero, if_neg hki]
  unfold gen svGen
  rw [map_add, MvPolynomial.aeval_rename, hbase, map_mul, hmask, MvPolynomial.aeval_X, hv4]
  by_cases hki : k = i
  · subst k
    simp only [revGen, eq_self, if_true, one_mul]
    change Polynomial.C (ksGen n m q α β i) +
      (Polynomial.X - Polynomial.C (ksGen n m q α β i)) = Polynomial.X
    ring
  · rw [if_neg hki, zero_mul, add_zero, revGen, if_neg hki]
    rfl

/-- The specialization commutes with substituting an arbitrary polynomial
into all coordinates of the six-seed generator. -/
theorem bind_gen_aeval_reviveSeed {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (hγ : Function.Injective γ)
    (i : Fin n) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.aeval (reviveSeed (q := q) α β γ i) (bind₁ (gen n m q α β γ) f) =
      MvPolynomial.aeval (revGen n m q α β i) f := by
  rw [MvPolynomial.aeval_bind₁]
  simp only [gen_aeval_reviveSeed n m q α β γ hγ i]

end SparseRatInterp

#print axioms SparseRatInterp.gen_aeval_reviveSeed
#print axioms SparseRatInterp.bind_gen_aeval_reviveSeed

end

namespace SparseRatInterp

theorem _root_.solution {F : Type} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (hγ : Function.Injective γ)
    (i : Fin n) (f : MvPolynomial (Fin n) F) :
    let φ : Fin 6 → Polynomial (MvPolynomial (Fin 4) F) := fun j =>
      if hj : (j : ℕ) < 4 then Polynomial.C (X ⟨j.val, hj⟩)
      else if j = 4 then Polynomial.X - Polynomial.C (ksGen n m q α β i)
      else Polynomial.C (C (γ i))
    MvPolynomial.aeval φ (bind₁ (gen n m q α β γ) f) =
      MvPolynomial.aeval (revGen n m q α β i) f := bind_gen_aeval_reviveSeed n m q α β γ hγ i f

end SparseRatInterp
