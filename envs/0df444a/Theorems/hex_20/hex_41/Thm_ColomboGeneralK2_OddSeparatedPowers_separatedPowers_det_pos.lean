-- Prove2me | Theorems.hex_20.hex_41.Thm_ColomboGeneralK2_OddSeparatedPowers_separatedPowers_det_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.separatedPowers_det_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:01.724349+00:00
-- url     : https://prove2.me/theorems/20414bb3-1cd8-5bb5-9746-31222e355de7
-- title:
--   Odd Separated Powers: separated Powers det pos
-- statement:
--   The raw-matrix formulation of `separatedPowerMatrix_det_pos`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L565-L569
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L565-L569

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

theorem ColomboGeneralK2.OddSeparatedPowers.separatedPowers_det_pos {m r : Nat} {y z : Fin m → ℝ}
    (hy : StrictMono y) (hz : StrictMono z) (hyz : ∀ i j, y i < z j)
    (hmr : m - 1 ≤ r) :
    0 < (Matrix.of fun i j ↦ (z j - y i) ^ r : Matrix (Fin m) (Fin m) ℝ).det := by sorry
