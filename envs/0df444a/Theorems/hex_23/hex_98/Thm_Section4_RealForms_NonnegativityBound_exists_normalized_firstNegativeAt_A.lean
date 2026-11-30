-- Prove2me | Theorems.hex_23.hex_98.Thm_Section4_RealForms_NonnegativityBound_exists_normalized_firstNegativeAt_A
-- name    : Section4.RealForms.NonnegativityBound.exists_normalized_firstNegativeAt_A
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:19:04.381473+00:00
-- url     : https://prove2.me/theorems/23983059-609e-50d5-b462-9c0778a35836
-- title:
--   Nonnegativity Bound: exists normalized first Negative At A
-- statement:
--   In the nontrivial range, minimality of `A(k)` produces a normalized form whose first
--   negative coefficient occurs exactly at `A(k)`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L343-L381
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L343-L381

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.exists_normalized_firstNegativeAt_A (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hnontrivial : HasNegativeNormalizedForm k) :
    ∃ f : NormalizedRealModularForm (k : ℤ),
      NormalizedFirstNegativeAt f (A k) := by sorry
