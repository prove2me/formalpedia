-- Prove2me | Theorems.hex_05.hex_e6.Thm_Section4_RealForms_RealCuspForm_eq_zero_of_coeff_nonneg
-- name    : Section4.RealForms.RealCuspForm.eq_zero_of_coeff_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:48:57.733588+00:00
-- url     : https://prove2.me/theorems/05e62960-dc0f-50ce-b19f-8e8a169e9627
-- title:
--   Real Cusp Form: eq zero of coeff nonneg
-- statement:
--   A real level-one cusp form with coefficientwise-nonnegative q-expansion is zero.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealCuspSignChange.lean#L110-L115
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealCuspSignChange.lean#L110-L115

import Definitions.hex_f8.hex_1a.Def_Section4_LSeriesPositivity
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.LFunction
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
set_option autoImplicit false
open Filter Set
open scoped ComplexOrder MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms Section4.RealForms.RealCuspForm
variable {k : ℤ}

theorem Section4.RealForms.RealCuspForm.eq_zero_of_coeff_nonneg (hk : 0 < k) (f : RealCuspForm k)
    (hnonneg : ∀ n, 0 ≤ coeff f n) :
    f = 0 := by sorry
