-- Prove2me | Theorems.hex_3c.hex_71.Thm_Section4_RealForms_RealCuspForm_hasRealQExpansionAt
-- name    : Section4.RealForms.RealCuspForm.hasRealQExpansionAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:48:40.416273+00:00
-- url     : https://prove2.me/theorems/3c715a5f-c601-46c6-84fa-cb571824d2d4
-- title:
--   Real Cusp Form: has Real QExpansion At
-- statement:
--   The Real Cusp Form construction uses the has Real QExpansion At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L166-L168
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L166-L168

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

theorem Section4.RealForms.RealCuspForm.hasRealQExpansionAt (f : RealCuspForm k) :
    HasRealQExpansionAt 1 (f : CuspForm 𝒮ℒ k) := by sorry
