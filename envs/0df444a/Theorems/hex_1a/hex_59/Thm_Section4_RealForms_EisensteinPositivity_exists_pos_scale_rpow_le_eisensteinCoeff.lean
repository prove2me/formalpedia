-- Prove2me | Theorems.hex_1a.hex_59.Thm_Section4_RealForms_EisensteinPositivity_exists_pos_scale_rpow_le_eisensteinCoeff
-- name    : Section4.RealForms.EisensteinPositivity.exists_pos_scale_rpow_le_eisensteinCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:52:21.178745+00:00
-- url     : https://prove2.me/theorems/1a59f601-9495-4a4b-8889-3e34f8dfdf51
-- title:
--   Eisenstein Positivity: exists pos scale rpow le eisenstein Coeff
-- statement:
--   Qualitative lower growth in a form that hides the exact Bernoulli normalization: there is a
--   positive constant times `n^(k-1)` below every positive-index Eisenstein coefficient.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L117-L123
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L117-L123

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity

theorem Section4.RealForms.EisensteinPositivity.exists_pos_scale_rpow_le_eisensteinCoeff (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ ((k : ℝ) - 1) ≤
        EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n := by sorry
