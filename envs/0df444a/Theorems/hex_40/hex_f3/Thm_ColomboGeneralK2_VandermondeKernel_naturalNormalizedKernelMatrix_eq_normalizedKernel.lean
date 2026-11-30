-- Prove2me | Theorems.hex_40.hex_f3.Thm_ColomboGeneralK2_VandermondeKernel_naturalNormalizedKernelMatrix_eq_normalizedKernel
-- name    : ColomboGeneralK2.VandermondeKernel.naturalNormalizedKernelMatrix_eq_normalizedKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:01.22972+00:00
-- url     : https://prove2.me/theorems/40f37e75-874b-5990-87e9-e31398dddf63
-- title:
--   Vandermonde Kernel: natural Normalized Kernel Matrix eq normalized Kernel
-- statement:
--   The concrete normalized kernel is exactly the abstract `[C,I]` matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L555-L560
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L555-L560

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

theorem ColomboGeneralK2.VandermondeKernel.naturalNormalizedKernelMatrix_eq_normalizedKernel (m : Nat)
    (x : Fin (2 * m) → K) :
    naturalNormalizedKernelMatrix m x =
      ColomboGeneralK2.normalizedKernel (kernelLowBlock m x) := by sorry
