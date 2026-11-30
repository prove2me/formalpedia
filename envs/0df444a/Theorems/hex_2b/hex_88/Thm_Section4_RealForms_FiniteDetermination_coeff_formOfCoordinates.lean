-- Prove2me | Theorems.hex_2b.hex_88.Thm_Section4_RealForms_FiniteDetermination_coeff_formOfCoordinates
-- name    : Section4.RealForms.FiniteDetermination.coeff_formOfCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:54:10.747728+00:00
-- url     : https://prove2.me/theorems/2b881ed1-788b-59d7-af04-a7d80cba1d81
-- title:
--   Finite Determination: coeff form Of Coordinates
-- statement:
--   The affine half-space formula is exactly the coefficient formula for the normalized form
--   represented by `v`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L77-L86
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L77-L86

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.coeff_formOfCoordinates (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (v : RealCuspForm.Coordinates.Space (k : ℤ)) (n : ℕ) :
    NormalizedRealModularForm.coeff (formOfCoordinates k hkpos hk4 v) n =
      EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n +
        RealCuspForm.Coordinates.coeffContinuous n v := by sorry
