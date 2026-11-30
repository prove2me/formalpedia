-- Prove2me | Theorems.hex_32.hex_79.Thm_Section4_RealForms_EisensteinDecomposition_coeff_eq_eisenstein_add_coordinate
-- name    : Section4.RealForms.EisensteinDecomposition.coeff_eq_eisenstein_add_coordinate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:00.215405+00:00
-- url     : https://prove2.me/theorems/32795348-75da-4d27-9746-77ac12606e4f
-- title:
--   Eisenstein Decomposition: coeff eq eisenstein add coordinate
-- statement:
--   In cusp coordinates, every coefficient of a normalized form is the corresponding
--   Eisenstein coefficient plus the linear cusp coefficient functional.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L181-L202
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L181-L202

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition

theorem Section4.RealForms.EisensteinDecomposition.coeff_eq_eisenstein_add_coordinate (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) (n : ℕ) :
    NormalizedRealModularForm.coeff f n = eisensteinCoeff k hkpos hk4 n +
      RealCuspForm.Coordinates.coeffContinuous n (cuspCoordinates k hkpos hk4 f) := by sorry
