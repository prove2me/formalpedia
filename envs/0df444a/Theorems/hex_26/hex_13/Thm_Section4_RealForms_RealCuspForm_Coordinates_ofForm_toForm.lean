-- Prove2me | Theorems.hex_26.hex_13.Thm_Section4_RealForms_RealCuspForm_Coordinates_ofForm_toForm
-- name    : Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:45:58.776944+00:00
-- url     : https://prove2.me/theorems/26137629-f336-448f-8e90-368bbb318f0b
-- title:
--   Coordinates: of Form to Form
-- statement:
--   The Coordinates construction uses the of Form to Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L242-L244
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L242-L244

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
variable (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) (h : ℝ)
open Section4.RealForms.RealCuspForm
variable {k : ℤ}
open Section4.RealForms.RealCuspForm.Coordinates
noncomputable section

theorem Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm (v : Space k) :
    ofForm k (toForm k v) = v := by sorry
