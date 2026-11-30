-- Prove2me | Theorems.hex_37.hex_ec.Thm_ColomboGeneralK2_OddSeparatedPowers_shifted_minors_product_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.shifted_minors_product_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:23.670783+00:00
-- url     : https://prove2.me/theorems/37ec094a-1390-536c-a84e-06d503d1f1a4
-- title:
--   Odd Separated Powers: shifted minors product pos
-- statement:
--   Every Cauchy--Binet summand in the shifted factorisation is strictly
--   positive.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L523-L534
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L523-L534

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

theorem ColomboGeneralK2.OddSeparatedPowers.shifted_minors_product_pos {m r : Nat} {c : ℝ} {y z : Fin m → ℝ}
    (hy : StrictMono y) (hz : StrictMono z) (hypos : ∀ i, 0 < c - y i)
    (hzpos : ∀ j, 0 < z j - c) (e : Fin m ↪o Fin (r + 1)) :
    0 < ((shiftedLeft m r c y).submatrix id e).det *
      ((shiftedRight m r c z).submatrix e id).det := by sorry
