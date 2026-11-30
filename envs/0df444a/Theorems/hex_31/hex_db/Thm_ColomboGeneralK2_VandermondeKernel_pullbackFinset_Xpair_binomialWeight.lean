-- Prove2me | Theorems.hex_31.hex_db.Thm_ColomboGeneralK2_VandermondeKernel_pullbackFinset_Xpair_binomialWeight
-- name    : ColomboGeneralK2.VandermondeKernel.pullbackFinset_Xpair_binomialWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:31:09.99864+00:00
-- url     : https://prove2.me/theorems/31db8733-e74e-5952-b066-0e00c45ed20d
-- title:
--   Vandermonde Kernel: pullback Finset Xpair binomial Weight
-- statement:
--   The concrete anti-diagonal pullback is the Colombo difference-power matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L349-L355
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L349-L355

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.pullbackFinset_Xpair_binomialWeight (m : Nat) (x : Fin (2 * m) → K) :
    ColomboGeneralK2.pullbackFinset (Xpair m x) (binomialWeight m)
        (Finset.univ : Finset (Fin (m + 2))) =
      fun i j ↦ (x j - x i) ^ (2 * m + 3) := by sorry
