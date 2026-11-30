-- Prove2me | Theorems.hex_26.hex_e4.Thm_ColomboGeneralK2_OddSeparatedPowers_cauchyBinet_fixed_embedding
-- name    : ColomboGeneralK2.OddSeparatedPowers.cauchyBinet_fixed_embedding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:40.872489+00:00
-- url     : https://prove2.me/theorems/26e4cfa0-6a86-4203-8912-eb86ff45b76f
-- title:
--   Odd Separated Powers: cauchy Binet fixed embedding
-- statement:
--   The contribution of all reorderings of one fixed increasing subset is
--   the product of the corresponding two minors.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L369-L404
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L369-L404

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

theorem ColomboGeneralK2.OddSeparatedPowers.cauchyBinet_fixed_embedding {m n : Nat}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (e : Fin m ↪o Fin n) :
    (∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
      Equiv.Perm.sign σ * ∏ i, A (σ i) (e (τ i)) * B (e (τ i)) i) =
      (A.submatrix id e).det * (B.submatrix e id).det := by sorry
