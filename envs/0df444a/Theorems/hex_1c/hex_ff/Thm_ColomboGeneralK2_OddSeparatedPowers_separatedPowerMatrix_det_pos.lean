-- Prove2me | Theorems.hex_1c.hex_ff.Thm_ColomboGeneralK2_OddSeparatedPowers_separatedPowerMatrix_det_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.separatedPowerMatrix_det_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:28.689916+00:00
-- url     : https://prove2.me/theorems/1cffa6f1-e2af-5548-9217-45c00d0105c3
-- title:
--   Odd Separated Powers: separated Power Matrix det pos
-- statement:
--   Strict positivity of the separated-powers determinant in a strict gap.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L537-L562
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L537-L562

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

theorem ColomboGeneralK2.OddSeparatedPowers.separatedPowerMatrix_det_pos {m r : Nat} {y z : Fin m → ℝ}
    (hy : StrictMono y) (hz : StrictMono z) (hyz : ∀ i j, y i < z j)
    (hmr : m - 1 ≤ r) : 0 < (separatedPowerMatrix m r y z).det := by sorry
