-- Prove2me | solution 1 for PantheonSep.equation_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:38:29.305878+00:00
-- url     : https://prove2.me/submissions/e8a6be0e-c7db-48b4-96de-504501d8e9e8

import Mathlib
import Definitions.hex_bb.hex_13.Def_PantheonSep_ConjIsometry

set_option autoImplicit false

open scoped Matrix

open PantheonSep

namespace PantheonSep.Eq1

open Equiv

/-- Exactly `m!` permutations of `Fin (m+1)` send the last point to a given point. -/
lemma card_fiber (m : ℕ) (a : Fin (m + 1)) :
    (Finset.univ.filter (fun ρ : Perm (Fin (m + 1)) => ρ (Fin.last m) = a)).card =
      m.factorial := by
  have hbij : ∀ a b : Fin (m + 1),
      (Finset.univ.filter (fun ρ : Perm (Fin (m + 1)) => ρ (Fin.last m) = a)).card =
        (Finset.univ.filter (fun ρ : Perm (Fin (m + 1)) => ρ (Fin.last m) = b)).card := by
    intro a b
    refine Finset.card_bij (fun ρ _ => Equiv.swap a b * ρ) ?_ ?_ ?_
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      simp [Equiv.Perm.mul_apply, hρ]
    · intro ρ₁ _ ρ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      refine ⟨Equiv.swap a b * σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ]
      · simp [Equiv.swap_mul_self_mul]
  have hsum : ∑ b : Fin (m + 1),
      (Finset.univ.filter (fun ρ : Perm (Fin (m + 1)) => ρ (Fin.last m) = b)).card =
        (m + 1).factorial := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
    simp [Fintype.card_perm]
  have key : (m + 1) *
      (Finset.univ.filter (fun ρ : Perm (Fin (m + 1)) => ρ (Fin.last m) = a)).card =
        (m + 1) * m.factorial := by
    calc (m + 1) * (Finset.univ.filter (fun ρ : Perm (Fin (m + 1)) => ρ (Fin.last m) = a)).card
        = ∑ _b : Fin (m + 1),
            (Finset.univ.filter (fun ρ : Perm (Fin (m + 1)) => ρ (Fin.last m) = a)).card := by
          simp
      _ = ∑ b : Fin (m + 1),
            (Finset.univ.filter (fun ρ : Perm (Fin (m + 1)) => ρ (Fin.last m) = b)).card :=
          Finset.sum_congr rfl (fun b _ => hbij a b)
      _ = (m + 1).factorial := hsum
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) key

/-- The entries of `V` are real. -/
lemma V_star (m : ℕ) (ys : Fin m → Fin (m + 1)) (x : Fin (m + 1)) :
    star (antisymIso m ys x) = antisymIso m ys x := by
  unfold antisymIso
  simp [star_sum, apply_ite]

/-- Summing against a column of `V`. -/
lemma V_sum (m : ℕ) (x : Fin (m + 1)) (g : (Fin m → Fin (m + 1)) → ℂ) :
    ∑ ys, antisymIso m ys x * g ys =
      ((1 / Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) *
        ∑ π : Perm (Fin (m + 1)), if π (Fin.last m) = x then
          (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) * g (fun i => π (Fin.castSucc i)) else 0 := by
  unfold antisymIso
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : π (Fin.last m) = x
  · simp only [h, true_and, if_true]
    have : ∀ ys : Fin m → Fin (m + 1),
        (if ∀ i : Fin m, ys i = π (Fin.castSucc i) then
          (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) else 0) * g ys =
        if ys = (fun i => π (Fin.castSucc i)) then
          (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) * g ys else 0 := by
      intro ys
      by_cases hy : ys = (fun i => π (Fin.castSucc i))
      · rw [if_pos hy, if_pos (fun i => by rw [hy])]
      · rw [if_neg hy, if_neg (fun hh => hy (funext hh)), zero_mul]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp [h]

/-- The column `x'` of `U^{⊗m} V`. -/
lemma TV_apply (m : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (ys : Fin m → Fin (m + 1))
    (x' : Fin (m + 1)) :
    (tensorPowMat m U * antisymIso m) ys x' =
      ((1 / Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) *
        ∑ ρ : Perm (Fin (m + 1)), if ρ (Fin.last m) = x' then
          (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * ∏ i, U (ys i) (ρ (Fin.castSucc i)) else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (tensorPowMat m U ys _)]
  rw [V_sum]
  simp [tensorPowMat]

/-- For a fixed `ρ` with `ρ(last) = x'`, the sum over `π` is the cofactor determinant. -/
lemma inner_sum (m : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (x x' : Fin (m + 1))
    (ρ : Perm (Fin (m + 1))) (hρ : ρ (Fin.last m) = x') :
    (∑ π : Perm (Fin (m + 1)), if π (Fin.last m) = x then
        (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) *
          ((((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) *
            ∏ i, U (π (Fin.castSucc i)) (ρ (Fin.castSucc i))) else 0) =
      (U.updateRow x (Pi.single x' 1)).det := by
  symm
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ (fun σ => ?_)
  simp only [Equiv.coe_mulRight, Perm.mul_apply, hρ, Perm.sign_mul, Units.val_mul, Int.cast_mul]
  have hss : (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  by_cases hσ : σ x' = x
  · rw [if_pos hσ]
    have hprod : ∏ c, (U.updateRow x (Pi.single x' 1)) (σ c) c =
        ∏ i : Fin m, U (σ (ρ (Fin.castSucc i))) (ρ (Fin.castSucc i)) := by
      rw [← Equiv.prod_comp ρ, Fin.prod_univ_castSucc, hρ]
      rw [Matrix.updateRow_apply, if_pos hσ, Pi.single_eq_same, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Matrix.updateRow_apply, if_neg]
      intro h
      rw [← hσ] at h
      have h2 := σ.injective h
      rw [← hρ] at h2
      exact (Fin.castSucc_lt_last i).ne (ρ.injective h2)
    rw [hprod]
    linear_combination (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
      (∏ i : Fin m, U (σ (ρ (Fin.castSucc i))) (ρ (Fin.castSucc i))) * (-hss)
  · rw [if_neg hσ]
    have : ∏ c, (U.updateRow x (Pi.single x' 1)) (σ c) c = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm x))
      rw [Matrix.updateRow_apply, if_pos (by simp), Pi.single_apply, if_neg]
      intro h
      apply hσ
      rw [← h]
      simp
    rw [this, mul_zero]

/-- `V† U^{⊗m} V` is the transposed adjugate (the cofactor matrix) of `U`, for every `U`. -/
lemma main (m : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (antisymIso m)ᴴ * tensorPowMat m U * antisymIso m = (Matrix.adjugate U)ᵀ := by
  ext x x'
  rw [Matrix.transpose_apply, Matrix.adjugate_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, V_star]
  rw [V_sum]
  simp only [TV_apply]
  set c : ℂ := ((1 / Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) with hcdef
  have hc : c * c * (m.factorial : ℂ) = 1 := by
    have h1 : Real.sqrt (m.factorial : ℝ) * Real.sqrt (m.factorial : ℝ) = m.factorial :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have h2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hcdef, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    rw [div_mul_div_comm, one_mul, h1, one_div_mul_cancel h2, Complex.ofReal_one]
  have key : (∑ π : Perm (Fin (m + 1)), if π (Fin.last m) = x then
        (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) *
          (c * ∑ ρ : Perm (Fin (m + 1)), if ρ (Fin.last m) = x' then
            (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) *
              ∏ i, U (π (Fin.castSucc i)) (ρ (Fin.castSucc i)) else 0) else 0) =
      c * ((m.factorial : ℂ) * (U.updateRow x (Pi.single x' 1)).det) := by
    have step1 : ∀ π : Perm (Fin (m + 1)), (if π (Fin.last m) = x then
        (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) *
          (c * ∑ ρ : Perm (Fin (m + 1)), if ρ (Fin.last m) = x' then
            (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) *
              ∏ i, U (π (Fin.castSucc i)) (ρ (Fin.castSucc i)) else 0) else 0) =
        c * ∑ ρ : Perm (Fin (m + 1)), if ρ (Fin.last m) = x' then
          (if π (Fin.last m) = x then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) *
            ((((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) *
              ∏ i, U (π (Fin.castSucc i)) (ρ (Fin.castSucc i))) else 0) else 0 := by
      intro π
      by_cases hπ : π (Fin.last m) = x
      · simp only [hπ, if_true, Finset.mul_sum, mul_ite, mul_zero]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        split_ifs <;> ring
      · simp [hπ]
    rw [Finset.sum_congr rfl (fun π _ => step1 π), ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    have step2 : ∀ ρ : Perm (Fin (m + 1)), (∑ π : Perm (Fin (m + 1)),
        if ρ (Fin.last m) = x' then
          (if π (Fin.last m) = x then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) *
            ((((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) *
              ∏ i, U (π (Fin.castSucc i)) (ρ (Fin.castSucc i))) else 0) else 0) =
        if ρ (Fin.last m) = x' then (U.updateRow x (Pi.single x' 1)).det else 0 := by
      intro ρ
      by_cases hρ : ρ (Fin.last m) = x'
      · simp only [hρ, if_true]
        exact inner_sum m U x x' ρ hρ
      · simp [hρ]
    rw [Finset.sum_congr rfl (fun ρ _ => step2 ρ), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, card_fiber, nsmul_eq_mul]
  rw [key]
  linear_combination (U.updateRow x (Pi.single x' 1)).det * hc

end PantheonSep.Eq1

open PantheonSep.Eq1

/-- **Equation (1) (Section 4)**, arXiv:2609.38704v1, p. 13. For every `d ≥ 1` (here `d = m + 1`)
and every unitary `U` on `ℂ^d`, the complex conjugate of `U` in the standard basis is exactly
`U* = det(U)⁻¹ · V† U^{⊗(d−1)} V`, with `V = ∑_x |x̄⟩⟨x|` the antisymmetric isometry. -/
theorem solution (m : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ) :
    U.map star = (U.det)⁻¹ • ((antisymIso m)ᴴ * tensorPowMat m U * antisymIso m) := by
  have hUU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hdet : U.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hUU
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hadj : Matrix.adjugate U = U.det • Uᴴ := by
    calc Matrix.adjugate U = (Uᴴ * U) * Matrix.adjugate U := by rw [hUU, Matrix.one_mul]
      _ = Uᴴ * (U * Matrix.adjugate U) := by rw [Matrix.mul_assoc]
      _ = U.det • Uᴴ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [main, hadj, Matrix.transpose_smul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  ext i j
  simp [Matrix.conjTranspose_apply]
