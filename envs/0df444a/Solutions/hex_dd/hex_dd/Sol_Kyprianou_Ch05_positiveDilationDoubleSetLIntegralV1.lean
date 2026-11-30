-- Prove2me | solution 1 for Kyprianou.Ch05.positiveDilationDoubleSetLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:24:31.815046+00:00
-- url     : https://prove2.me/submissions/82c39ab2-3378-4b9e-a0b4-393e9235773a

import Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Two-dimensional nonnegative rectangle dilation. -/
theorem solution (x : Real) (hx : 0 < x) (k : Real × Real → ENNReal) (hk : Measurable k)
    (A B : Set Real) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ u in (fun u : Real => u/x) ⁻¹' A,
      ∫⁻ y in (fun y : Real => y/x) ⁻¹' B, k (u,y)) =
      ∫⁻ u in A, ∫⁻ y in B, ENNReal.ofReal (x^2) * k (x*u,x*y) := by
  let C := (fun y : Real => y/x) ⁻¹' B
  let g : Real × Real → ENNReal := fun p => k (x*p.1,x*p.2)
  have hg : Measurable g := by fun_prop
  have hm : Measurable (fun u : Real => ∫⁻ y in C, k (u,y)) :=
    hk.lintegral_prod_right'
  have he (u : Real) : (∫⁻ y in C, k (x*u,y)) =
      ENNReal.ofReal x * ∫⁻ y in B, g (u,y) :=
    Kyprianou.Ch05.positiveDilationSetLIntegralV1 x hx _
      (hk.comp measurable_prodMk_left) B hB
  have hs (u : Real) : (∫⁻ y in B, ENNReal.ofReal (x^2) * g (u,y)) =
      ENNReal.ofReal (x^2) * ∫⁻ y in B, g (u,y) :=
    lintegral_const_mul _ (hg.comp measurable_prodMk_left)
  change (∫⁻ u in (fun u : Real => u/x) ⁻¹' A, ∫⁻ y in C, k (u,y)) =
    ∫⁻ u in A, ∫⁻ y in B, ENNReal.ofReal (x^2) * g (u,y)
  rw [Kyprianou.Ch05.positiveDilationSetLIntegralV1 x hx _ hm A hA]
  simp_rw [he, hs]
  rw [lintegral_const_mul _ hg.lintegral_prod_right',
    lintegral_const_mul _ hg.lintegral_prod_right',
    ← mul_assoc, ← ENNReal.ofReal_mul hx.le, ← pow_two]
