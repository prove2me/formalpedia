-- Prove2me | Theorems.hex_29.hex_5d.Thm_ColomboGeneralK2_OddSeparatedPowers_shiftedLeft_minor_signed_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.shiftedLeft_minor_signed_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:51.29392+00:00
-- url     : https://prove2.me/theorems/295d349c-2aae-58ba-99d0-8217e5737cc4
-- title:
--   Odd Separated Powers: shifted Left minor signed pos
-- statement:
--   After the row reversal, every maximal minor of the left shifted factor
--   has positive signed determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L449-L487
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L449-L487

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

theorem ColomboGeneralK2.OddSeparatedPowers.shiftedLeft_minor_signed_pos {m r : Nat} {c : ℝ} {y : Fin m → ℝ}
    (hy : StrictMono y) (hypos : ∀ i, 0 < c - y i) (e : Fin m ↪o Fin (r + 1)) :
    0 < ((Fin.revPerm (n := m)).sign : ℝ) *
      ((shiftedLeft m r c y).submatrix id e).det := by sorry
