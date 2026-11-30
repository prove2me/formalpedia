-- Prove2me | Theorems.hex_04.hex_04.Thm_ColomboGeneralK2_OddSeparatedPowers_rectangular_det_mul
-- name    : ColomboGeneralK2.OddSeparatedPowers.rectangular_det_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:27.703045+00:00
-- url     : https://prove2.me/theorems/04047aab-fd42-461e-aae7-5b363c3df90d
-- title:
--   Odd Separated Powers: rectangular det mul
-- statement:
--   Cauchy--Binet for the finite rectangular matrices needed here, indexed by
--   increasing embeddings of finite ordinals.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L408-L443
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L408-L443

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

theorem ColomboGeneralK2.OddSeparatedPowers.rectangular_det_mul {m n : Nat} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (A * B).det = ∑ e : Fin m ↪o Fin n,
      (A.submatrix id e).det * (B.submatrix e id).det := by sorry
