-- Prove2me | Theorems.hex_12.hex_dd.Thm_Section4_RealForms_EisensteinDecomposition_existsUnique_coordinates
-- name    : Section4.RealForms.EisensteinDecomposition.existsUnique_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:51:48.994481+00:00
-- url     : https://prove2.me/theorems/12dda328-529c-54b7-81e6-d8ac5a9a5824
-- title:
--   Eisenstein Decomposition: exists Unique coordinates
-- statement:
--   The Euclidean coordinate vector in the Eisenstein-cusp decomposition is unique.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L160-L171
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L160-L171

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition

theorem Section4.RealForms.EisensteinDecomposition.existsUnique_coordinates (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) :
    ∃! v : RealCuspForm.Coordinates.Space (k : ℤ),
      f.1 = eisenstein k hkpos hk4 + RealCuspForm.toRealModularForm
        (RealCuspForm.Coordinates.toForm (k : ℤ) v) := by sorry
