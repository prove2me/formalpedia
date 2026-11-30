-- Prove2me | Theorems.hex_1f.hex_5c.Thm_Section4_RealForms_EisensteinPositivity_pow_le_sigma
-- name    : Section4.RealForms.EisensteinPositivity.pow_le_sigma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:54.897497+00:00
-- url     : https://prove2.me/theorems/1f5c4b05-ddf1-4c8e-af30-bc56739b5919
-- title:
--   Eisenstein Positivity: pow le sigma
-- statement:
--   The divisor sum contains the divisor `n` itself, so it is at least `n^a`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L82-L86
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L82-L86

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity

theorem Section4.RealForms.EisensteinPositivity.pow_le_sigma (a n : ℕ) (hn : n ≠ 0) :
    n ^ a ≤ ArithmeticFunction.sigma a n := by sorry
