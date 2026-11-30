-- Prove2me | Theorems.hex_37.hex_71.Thm_ColomboGeneralK2_OddSeparatedPowers_support_sum_monomial_subset
-- name    : ColomboGeneralK2.OddSeparatedPowers.support_sum_monomial_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:30.194133+00:00
-- url     : https://prove2.me/theorems/37713515-9557-52c7-b3d1-77d0676bc425
-- title:
--   Odd Separated Powers: support sum monomial subset
-- statement:
--   The support of a finite sum of monomials is contained in the set of their
--   exponents.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L115-L127
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L115-L127

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section

theorem ColomboGeneralK2.OddSeparatedPowers.support_sum_monomial_subset {m : Nat} (e : Fin m → Nat) (a : Fin m → ℝ) :
    (∑ j, Polynomial.monomial (e j) (a j)).support ⊆ Finset.univ.image e := by sorry
