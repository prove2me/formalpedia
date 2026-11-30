-- Prove2me | Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
-- name    : Section4.RealForms.EisensteinDecomposition.cuspPart_toRealModularForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:49:52.305772+00:00
-- url     : https://prove2.me/theorems/14740e9a-dafd-4e47-9d3a-0035456249b3
-- title:
--   Eisenstein Decomposition: cusp Part to Real Modular Form
-- statement:
--   The Eisenstein Decomposition construction uses the cusp Part to Real Modular Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L109-L116
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L109-L116

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition

theorem Section4.RealForms.EisensteinDecomposition.cuspPart_toRealModularForm (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) :
    RealCuspForm.toRealModularForm (cuspPart k hkpos hk4 f) =
      cuspDifference k hkpos hk4 f := by sorry
