-- Prove2me | Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
-- name    : Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:45:58.176871+00:00
-- url     : https://prove2.me/theorems/17004ebf-abc1-4034-86fe-0115c69127f6
-- title:
--   Coordinates: coeff Continuous apply
-- statement:
--   The Coordinates construction uses the coeff Continuous apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L258-L260
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L258-L260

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

theorem Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply (n : ℕ) (v : Space k) :
    coeffContinuous n v = RealCuspForm.coeff (toForm k v) n := by sorry

attribute [defeq] Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
