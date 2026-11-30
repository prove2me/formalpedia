-- Prove2me | Theorems.hex_2a.hex_48.Thm_Section4_RealForms_FiniteDetermination_exists_bounded_negative_witness_levelOne
-- name    : Section4.RealForms.FiniteDetermination.exists_bounded_negative_witness_levelOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:56:06.700891+00:00
-- url     : https://prove2.me/theorems/2a487dab-eef5-425f-a8b8-37f311376416
-- title:
--   Finite Determination: exists bounded negative witness level One
-- statement:
--   Equivalently, if a normalized form has any negative coefficient, then it already has one at
--   a positive index bounded uniformly in terms of the weight.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L306-L321
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L306-L321

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.exists_bounded_negative_witness_levelOne (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ N : ℕ, ∀ f : NormalizedRealModularForm (k : ℤ),
      (∃ n, NormalizedRealModularForm.coeff f n < 0) →
        ∃ n, 1 ≤ n ∧ n ≤ N ∧ NormalizedRealModularForm.coeff f n < 0 := by sorry
