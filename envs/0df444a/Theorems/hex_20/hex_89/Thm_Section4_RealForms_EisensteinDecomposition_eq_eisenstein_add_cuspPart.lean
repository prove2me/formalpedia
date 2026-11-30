-- Prove2me | Theorems.hex_20.hex_89.Thm_Section4_RealForms_EisensteinDecomposition_eq_eisenstein_add_cuspPart
-- name    : Section4.RealForms.EisensteinDecomposition.eq_eisenstein_add_cuspPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:05.220282+00:00
-- url     : https://prove2.me/theorems/2089ea46-bfc3-458e-9199-2a7c55f6dd37
-- title:
--   Eisenstein Decomposition: eq eisenstein add cusp Part
-- statement:
--   Every normalized real modular form is the normalized Eisenstein series plus its cusp
--   part.  This statement is independent of any basis of the cusp-form space.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L120-L125
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L120-L125

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition

theorem Section4.RealForms.EisensteinDecomposition.eq_eisenstein_add_cuspPart (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (f : NormalizedRealModularForm (k : ℤ)) :
    f.1 = eisenstein k hkpos hk4 +
      RealCuspForm.toRealModularForm (cuspPart k hkpos hk4 f) := by sorry
