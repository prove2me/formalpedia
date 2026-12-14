-- Prove2me | solution 1 for FourCubes.Minimum.minimum_line_homogeneous_factor_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:38:06.238188+00:00
-- url     : https://prove2.me/submissions/dea2ed5b-1ac0-4131-a00f-7fed770bdefa

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Theorems.hex_f2.hex_69.Thm_FourCubes_Minimum_line_degree_loses_third_slot
import Theorems.hex_c6.hex_db.Thm_FourCubes_Minimum_linear_intersection_missing_slot
import Theorems.hex_b8.hex_d2.Thm_FourCubes_Minimum_minimum_intersection_linear_shape
import Theorems.hex_8d.hex_7e.Thm_FourCubes_Minimum_minimum_linearNumerator_eq_sum
import Theorems.hex_08.hex_5c.Thm_FourCubes_Minimum_minimum_linear_form_zero

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial











/-- A polynomial U-linear factor of the line degree vanishes on three
distinct base-point slots after the positive constant factor is removed. -/
private theorem line_intersection_three_zeroes {K F : Type*} [Field K] [Field F]
    (includePoly : MvPolynomial TestVariable K →+* F)
    (hinj : Function.Injective includePoly)
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K)
    {i j : Fin 6} (constantWeight linearWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + linearWeight k =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k)
    (regular : MvPolynomial TestVariable K)
    (hregular : includePoly regular =
      includePoly ((∏ k : Fin 6, X (.inl k) ^ linearWeight k) * linearNumerator zCoeff bCoeff) /
        includePoly (∏ k : Fin 6, X (.inl k))) :
    bCoeff i = 0 ∧ bCoeff j = 0 ∧
      ∃ k, k ≠ i ∧ k ≠ j ∧ bCoeff k = 0 := by
  obtain ⟨hi, hj, k, hki, hkj, hk⟩ :=
    line_degree_loses_third_slot constantWeight linearWeight hweight hpositive
  have vanish (l : Fin 6) (hl : linearWeight l = 0) : bCoeff l = 0 :=
    linear_intersection_missing_slot includePoly hinj zCoeff bCoeff linearWeight l hl regular hregular
  exact ⟨vanish i hi, vanish j hj, k, hki, hkj, vanish k hk⟩



















/-- The U-linear factor of a line-degree product is zero for the concrete
six base points of the manuscript. -/
private theorem line_intersection_linear_factor_zero {K F : Type*} [Field K] [Field F]
    (ω : K) (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (includePoly : MvPolynomial TestVariable K →+* F)
    (hinj : Function.Injective includePoly)
    (zCoeff : Fin 3 → K) {i j : Fin 6} (hij : i ≠ j)
    (constantWeight linearWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + linearWeight k =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k)
    (regular : MvPolynomial TestVariable K)
    (hregular : includePoly regular =
      includePoly ((∏ k : Fin 6, X (.inl k) ^ linearWeight k) *
        linearNumerator zCoeff (minimumBaseLinearValue ω zCoeff)) /
        includePoly (∏ k : Fin 6, X (.inl k))) : regular = 0 := by
  obtain ⟨hi, hj, k, hki, hkj, hk⟩ := line_intersection_three_zeroes
    includePoly hinj zCoeff (minimumBaseLinearValue ω zCoeff)
    constantWeight linearWeight hweight hpositive regular hregular
  have hzero := minimum_linear_form_zero ω hω hbasis zCoeff i j k hij hki.symm hkj.symm hi hj hk
  apply hinj
  rw [hregular, hzero]
  simp [linearNumerator, minimumBaseLinearValue]































end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial






























































/-- Connect the actual U-linear shape to the divisibility test for a line
degree. A genuine U-linear factor must vanish when the other factor has a
positive e degree and the product has the weight of the joining line. -/
theorem _root_.solution {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) {d : Fin 7 → ℕ}
    (hhom : p.IsWeightedHomogeneous minimumVariableWeight d) (hU : d 6 = 1)
    {i j : Fin 6} (hij : i ≠ j) (constantWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + d ⟨k.val, by omega⟩ =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k) : p = 0 := by
  obtain ⟨coeff, hc⟩ := minimum_intersection_linear_shape ω includePoly hinj hp hhom hU
  let E : MvPolynomial TestVariable K := ∏ k : Fin 6, X (.inl k) ^ d ⟨k.val, by omega⟩
  let L : MvPolynomial TestVariable K := ∏ k : Fin 6, X (.inl k)
  let u : F := ∑ k : Fin 3, algebraMap K F (coeff k) * minimumShiftedCoordinate ω includePoly k
  have hL : includePoly L ≠ 0 := by
    dsimp [L]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero_iff includePoly hinj).mpr (X_ne_zero _)
  have hC (k : Fin 3) : includePoly (C (coeff k)) = algebraMap K F (coeff k) := includePoly.commutes _
  have hnum : includePoly (linearNumerator coeff (minimumBaseLinearValue ω coeff)) = u * includePoly L := by
    rw [minimum_linearNumerator_eq_sum, map_sum]
    dsimp [u]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, hC, minimumShiftedNumerator_image ω includePoly hinj k]
    have hLval : includePoly L = ∏ j : Fin 6, includePoly (X (.inl j)) := by
      unfold L
      rw [map_prod]
    rw [← hLval]
    ac_rfl
  have hpval : includePoly p = includePoly E * u := by
    unfold E u
    simp only [map_prod, map_pow]
    exact hc
  have hregular : includePoly p =
      includePoly (E * linearNumerator coeff (minimumBaseLinearValue ω coeff)) / includePoly L := by
    rw [hpval, map_mul, hnum, ← mul_assoc, mul_div_cancel_right₀ _ hL]
  exact line_intersection_linear_factor_zero ω hω hbasis includePoly.toRingHom hinj coeff hij
    constantWeight (fun k => d ⟨k.val, by omega⟩) hweight hpositive p hregular


section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum

end
