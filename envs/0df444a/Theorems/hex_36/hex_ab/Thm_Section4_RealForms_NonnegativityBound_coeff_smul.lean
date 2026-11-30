-- Prove2me | Theorems.hex_36.hex_ab.Thm_Section4_RealForms_NonnegativityBound_coeff_smul
-- name    : Section4.RealForms.NonnegativityBound.coeff_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:19:28.641792+00:00
-- url     : https://prove2.me/theorems/36abe28f-3717-4a0f-b0be-f98986e57c11
-- title:
--   Nonnegativity Bound: coeff smul
-- statement:
--   The Nonnegativity Bound construction uses the coeff smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L427-L431
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L427-L431

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.coeff_smul {k : ℤ} (r : ℝ) (f : RealModularForm k) (n : ℕ) :
    RealModularForm.coeff (r • f) n = r * RealModularForm.coeff f n := by sorry
