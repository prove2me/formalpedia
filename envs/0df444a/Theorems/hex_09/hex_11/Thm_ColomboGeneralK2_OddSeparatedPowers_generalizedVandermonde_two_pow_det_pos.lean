-- Prove2me | Theorems.hex_09.hex_11.Thm_ColomboGeneralK2_OddSeparatedPowers_generalizedVandermonde_two_pow_det_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_two_pow_det_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:32.131142+00:00
-- url     : https://prove2.me/theorems/09110781-0a6d-57ca-8009-6d24e0de3071
-- title:
--   Odd Separated Powers: generalized Vandermonde two pow det pos
-- statement:
--   At geometric positive nodes, a generalized Vandermonde is an ordinary
--   Vandermonde after transposition.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L181-L195
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L181-L195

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

theorem ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_two_pow_det_pos {m : Nat} {e : Fin m → Nat}
    (he : StrictMono e) :
    0 < (generalizedVandermonde m (fun i ↦ (2 : ℝ) ^ (i : Nat)) e).det := by sorry
