-- Prove2me | Theorems.hex_0d.hex_6c.Thm_Section4_RealForms_RealCuspForm_toRealModularForm_injective
-- name    : Section4.RealForms.RealCuspForm.toRealModularForm_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:00.904423+00:00
-- url     : https://prove2.me/theorems/0d6cc8dd-7710-567a-be7e-c3f22bf516cd
-- title:
--   Real Cusp Form: to Real Modular Form injective
-- statement:
--   The Real Cusp Form construction uses the to Real Modular Form injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L189-L193
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/RealForms.lean#L189-L193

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

theorem Section4.RealForms.RealCuspForm.toRealModularForm_injective : Function.Injective (toRealModularForm (k := k)) := by sorry
