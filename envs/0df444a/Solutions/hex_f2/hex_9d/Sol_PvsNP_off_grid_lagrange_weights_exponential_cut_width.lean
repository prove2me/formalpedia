-- Prove2me | solution 1 for PvsNP.off_grid_lagrange_weights_exponential_cut_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:44:38.318555+00:00
-- url     : https://prove2.me/submissions/f6fbe6d2-718f-4194-b3f1-df72a60dcf54

import Mathlib

set_option autoImplicit false

namespace PvsNP.CauchyWeightRank

open Finset Polynomial
open scoped BigOperators

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J] [DecidableEq J]

/-- Clearing denominators in a dependence among Cauchy columns leaves a
low-degree polynomial whose value at each pole isolates its coefficient. -/
theorem cauchy_has_trivial_kernel (u : I → F) (v : J → F)
    (uInj : Function.Injective u) (vInj : Function.Injective v)
    (separate : ∀ i j, u i ≠ v j) (enoughRows : Fintype.card J ≤ Fintype.card I)
    (c : J → F) (annihilates : ∀ i, ∑ j : J, c j / (u i - v j) = 0) : c = 0 := by
  classical
  funext j
  let term (k : J) : F[X] := C (c k) * ∏ a ∈ (univ : Finset J).erase k, (X - C (v a))
  let p : F[X] := ∑ k : J, term k
  have pDegree : p.natDegree ≤ Fintype.card J - 1 := by
    unfold p
    apply natDegree_sum_le_of_forall_le
    intro k _
    unfold term
    apply natDegree_mul_le.trans
    simp only [natDegree_C, zero_add]
    refine (natDegree_prod_le _ _).trans ?_
    simp
  have atRow (i : I) : p.eval (u i) = 0 := by
    simp only [p, term, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    let D : F := ∏ a : J, (u i - v a)
    have termEq (k : J) :
        c k * (∏ a ∈ (univ : Finset J).erase k, (u i - v a)) =
          D * (c k / (u i - v k)) := by
      have splitD : (u i - v k) * (∏ a ∈ (univ : Finset J).erase k, (u i - v a)) = D :=
        mul_prod_erase _ (fun a => u i - v a) (mem_univ k)
      rw [← splitD]
      field_simp [sub_ne_zero.mpr (separate i k)]
    simp_rw [termEq, ← Finset.mul_sum, annihilates i, mul_zero]
  have jp : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  have pZero : p = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero p uInj atRow (by omega)
  have atPole : p.eval (v j) = c j * ∏ a ∈ (univ : Finset J).erase j, (v j - v a) := by
    simp only [p, term, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    refine sum_eq_single_of_mem j (mem_univ _) ?_
    intro b _ different
    have hmem : j ∈ (univ : Finset J).erase b := mem_erase.mpr ⟨Ne.symm different, mem_univ _⟩
    rw [prod_eq_zero hmem (sub_self _), mul_zero]
  have otherFactors :
      (∏ a ∈ (univ : Finset J).erase j, (v j - v a)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a ha
    exact sub_ne_zero.mpr (fun same => (mem_erase.mp ha).1 ((vInj same).symm))
  rw [pZero, eval_zero] at atPole
  exact (mul_eq_zero.mp atPole.symm).resolve_right otherFactors

/-- The Cauchy kernel has full column rank for enough distinct rows. -/
theorem cauchy_rank (u : I → F) (v : J → F)
    (uInj : Function.Injective u) (vInj : Function.Injective v)
    (separate : ∀ i j, u i ≠ v j) (enoughRows : Fintype.card J ≤ Fintype.card I) :
    Matrix.rank (fun i j => (u i - v j)⁻¹ : Matrix I J F) = Fintype.card J := by
  let M : Matrix I J F := fun i j => (u i - v j)⁻¹
  have injective : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    apply cauchy_has_trivial_kernel u v uInj vInj separate enoughRows c
    intro i
    have row := congrFun hc i
    change (M.mulVec c) i = 0 at row
    simpa [M, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm] using row
  change M.rank = _
  rw [Matrix.rank, LinearMap.finrank_range_of_inj injective, Module.finrank_eq_card_basis (Pi.basisFun F J)]

/-- Nonzero scalar multiples of reciprocal-sum weights force the full
width of the smaller Boolean address block across a matrix factorization. -/
theorem binary_cut_width {a b : ℕ} {W : Type*} [Fintype W]
    (sizeOrder : b ≤ a) (u : (Fin a → Bool) → F) (v : (Fin b → Bool) → F)
    (uInj : Function.Injective u) (vInj : Function.Injective v)
    (z scale : F) (scaleNonzero : scale ≠ 0) (offGrid : ∀ i j, z ≠ u i + v j)
    (left : Matrix (Fin a → Bool) W F) (right : Matrix W (Fin b → Bool) F)
    (factors : ∀ i j, (left * right) i j = scale / (z - u i - v j)) :
    2 ^ b ≤ Fintype.card W := by
  classical
  let U := fun i => z - u i
  let K : Matrix (Fin a → Bool) (Fin b → Bool) F := fun i j => (U i - v j)⁻¹
  have UInj : Function.Injective U := by
    intro i j same
    apply uInj
    simpa [U] using congrArg (fun w : F => z - w) same
  have distinct : ∀ i j, U i ≠ v j := by
    intro i j eq
    exact offGrid i j ((sub_eq_iff_eq_add.mp eq).trans (add_comm _ _))
  have rows : Fintype.card (Fin b → Bool) ≤ Fintype.card (Fin a → Bool) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) sizeOrder
  have kr := cauchy_rank U v UInj vInj distinct rows
  have matrixEq : left * right = scale • K := by
    ext i j
    change (left * right) i j = scale * (U i - v j)⁻¹
    rw [factors, div_eq_mul_inv]
  have scaled : (scale • K).rank = K.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors K (mem_nonZeroDivisors_of_ne_zero scaleNonzero)
  calc
    2 ^ b = K.rank := by simpa [K] using kr.symm
    _ = (left * right).rank := by rw [matrixEq, scaled]
    _ ≤ left.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card W := Matrix.rank_le_card_width _

private theorem translatedDenominator [DecidableEq F] (H : AddSubgroup F) [Fintype H] (a : H) :
    (∏ x ∈ (univ : Finset H).erase a, ((a : F) - x)) =
      ∏ x ∈ (univ : Finset H).erase (0 : H), (x : F) := by
  classical
  refine prod_bij (fun x _ => a - x) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro eq
    exact (mem_erase.mp hx).1 (sub_eq_zero.mp eq).symm
  · intro x _ y _ eq
    exact sub_right_inj.mp eq
  · intro y hy
    refine ⟨a-y, mem_erase.mpr ⟨?_, mem_univ _⟩, sub_sub_cancel _ _⟩
    intro eq
    exact (mem_erase.mp hy).1 (by simpa using congrArg (fun w : H => a-w) eq)
  · intro x _
    rfl

/-- All one-coordinate Lagrange weights in an additive subspace share
a nonzero numerator when read at an off-grid point. -/
theorem lagrange_weights_reciprocal [DecidableEq F] (H : AddSubgroup F) [Fintype H] (z : F)
    (outside : z ∉ H) :
    ∃ scale : F, scale ≠ 0 ∧ ∀ a : H,
      (Lagrange.basis (univ : Finset H) (fun x : H => (x : F)) a).eval z =
        scale / (z - a) := by
  classical
  let den : F := ∏ x ∈ (univ : Finset H).erase (0 : H), (x : F)
  let num : F := ∏ x : H, (z - (x : F))
  have denNZ : den ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro x hx
    exact fun eq => (mem_erase.mp hx).1 (Subtype.ext eq)
  have sep (x : H) : z - (x : F) ≠ 0 :=
    sub_ne_zero.mpr (fun eq => outside (eq.symm ▸ x.property))
  have numNZ : num ≠ 0 := prod_ne_zero_iff.mpr (fun x _ => sep x)
  refine ⟨num / den, div_ne_zero numNZ denNZ, ?_⟩
  intro a
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  rw [prod_mul_distrib, Finset.prod_inv_distrib, translatedDenominator]
  have split : (z - (a : F)) * (∏ x ∈ (univ : Finset H).erase a, (z - (x : F))) = num :=
    mul_prod_erase _ (fun x : H => z - (x : F)) (mem_univ a)
  change den⁻¹ * (∏ x ∈ (univ : Finset H).erase a, (z - (x : F))) = num / den / (z - a)
  rw [← split]
  field_simp [denNZ, sep a]

/-- A factorization of a Lagrange weight table across a cut of an additive
address basis has width at least the number of right-hand addresses. -/
theorem lagrange_binary_cut_width [DecidableEq F] {a b : ℕ} {W : Type*} [Fintype W]
    (H : AddSubgroup F) [Fintype H] (sizeOrder : b ≤ a)
    (u : (Fin a → Bool) → H) (v : (Fin b → Bool) → H)
    (uInj : Function.Injective u) (vInj : Function.Injective v)
    (z : F) (outside : z ∉ H)
    (left : Matrix (Fin a → Bool) W F) (right : Matrix W (Fin b → Bool) F)
    (factors : ∀ i j, (left * right) i j =
      (Lagrange.basis (univ : Finset H) (fun x : H => (x : F)) (u i + v j)).eval z) :
    2 ^ b ≤ Fintype.card W := by
  obtain ⟨scale, scaleNZ, weights⟩ := lagrange_weights_reciprocal H z outside
  refine binary_cut_width sizeOrder (fun i => (u i : F)) (fun j => (v j : F))
    (Subtype.val_injective.comp uInj) (Subtype.val_injective.comp vInj)
    z scale scaleNZ ?_ left right ?_
  · intro i j eq
    exact outside (eq.symm ▸ (u i + v j).property)
  · intro i j
    rw [factors, weights, AddSubgroup.coe_add, sub_add_eq_sub_sub]


end PvsNP.CauchyWeightRank

theorem solution {F W : Type} [Field F] [DecidableEq F] [Fintype W] {a b : ℕ}
    (H : AddSubgroup F) [Fintype H] (sizeOrder : b ≤ a)
    (u : (Fin a → Bool) → H) (v : (Fin b → Bool) → H)
    (uInj : Function.Injective u) (vInj : Function.Injective v)
    (z : F) (outside : z ∉ H)
    (left : Matrix (Fin a → Bool) W F) (right : Matrix W (Fin b → Bool) F)
    (factors : ∀ i j, (left * right) i j =
      (Lagrange.basis (Finset.univ : Finset H) (fun x : H => (x : F)) (u i + v j)).eval z) :
    2 ^ b ≤ Fintype.card W := by
  exact PvsNP.CauchyWeightRank.lagrange_binary_cut_width H sizeOrder
    u v uInj vInj z outside left right factors
