-- Prove2me | Theorems.hex_1f.hex_3b.Thm_Section4_RealForms_EisensteinDomination_half_nat_lt_sub_one
-- name    : Section4.RealForms.EisensteinDomination.half_nat_lt_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:51:12.239987+00:00
-- url     : https://prove2.me/theorems/1f3babd3-a1b4-5233-aa2d-d19c55f8d48f
-- title:
--   Eisenstein Domination: half nat lt sub one
-- statement:
--   The Eisenstein Domination construction uses the half nat lt sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L125-L128
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L125-L128

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination

theorem Section4.RealForms.EisensteinDomination.half_nat_lt_sub_one (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) :
    k / 2 < k - 1 := by sorry
