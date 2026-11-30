-- Prove2me | Theorems.hex_47.hex_c4.Thm_Section4_RealForms_EisensteinPositivity_eisensteinCoeff_pos
-- name    : Section4.RealForms.EisensteinPositivity.eisensteinCoeff_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:07.047481+00:00
-- url     : https://prove2.me/theorems/47c4d91b-e0fd-5c98-8b0d-844e3ed51111
-- title:
--   Eisenstein Positivity: eisenstein Coeff pos
-- statement:
--   Every positive-index coefficient of the normalized Eisenstein series is strictly positive.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L74-L79
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L74-L79

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity

theorem Section4.RealForms.EisensteinPositivity.eisensteinCoeff_pos (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (n : ℕ) (hn : 0 < n) :
    0 < EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n := by sorry
