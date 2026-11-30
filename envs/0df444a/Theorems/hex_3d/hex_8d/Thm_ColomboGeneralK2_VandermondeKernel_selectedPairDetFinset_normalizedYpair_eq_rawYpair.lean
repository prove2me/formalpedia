-- Prove2me | Theorems.hex_3d.hex_8d.Thm_ColomboGeneralK2_VandermondeKernel_selectedPairDetFinset_normalizedYpair_eq_rawYpair
-- name    : ColomboGeneralK2.VandermondeKernel.selectedPairDetFinset_normalizedYpair_eq_rawYpair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:25.924292+00:00
-- url     : https://prove2.me/theorems/3d8dca52-05cf-5bc3-8ab6-f6b17887f3da
-- title:
--   Vandermonde Kernel: selected Pair Det Finset normalized Ypair eq raw Ypair
-- statement:
--   The `Finset`-indexed two-pair minor API used by the complementary-minor
--   theorem is likewise invariant under row normalization.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L389-L397
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L389-L397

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

theorem ColomboGeneralK2.VandermondeKernel.selectedPairDetFinset_normalizedYpair_eq_rawYpair (m : Nat)
    (x : Fin (2 * m) → K) (S : Finset (Fin (m + 2))) :
    ColomboGeneralK2.selectedPairDetFinset (m := 2) (normalizedYpair m x) S =
      ColomboGeneralK2.selectedPairDetFinset (m := 2) (rawYpair m x) S := by sorry
