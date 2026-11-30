-- Prove2me | solution 1 for ascPochhammerTransform_comp_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:39:05.29016+00:00
-- url     : https://prove2.me/submissions/ad7363a1-2f7a-4a31-b578-5619290ed6fa

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Definitions.hex_e4.hex_32.Def_Pochhammer_PochhammerTransform

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable (R : Type*) [CommRing R]
theorem _root_.solution :
    (ascPochhammerTransform R).comp
      (ascPochhammerInverseTransform R) =
    LinearMap.id := by
  apply LinearMap.ext
  intro p
  exact ascPochhammerTransform_inverseTransform (R := R) p
