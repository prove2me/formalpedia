-- Prove2me | Theorems.hex_26.hex_71.Thm_ColomboGeneralK2_VandermondeKernel_normalizedKernelMatrix_highBlock
-- name    : ColomboGeneralK2.VandermondeKernel.normalizedKernelMatrix_highBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:54.762366+00:00
-- url     : https://prove2.me/theorems/2671aeee-d07c-5865-b18c-fe14cc21145d
-- title:
--   Vandermonde Kernel: normalized Kernel Matrix high Block
-- statement:
--   The promised identity high block holds after, and only after, row normalization.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L187-L194
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L187-L194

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

theorem ColomboGeneralK2.VandermondeKernel.normalizedKernelMatrix_highBlock (m : Nat) (x : Fin (2 * m) → K) :
    (normalizedKernelMatrix m x).submatrix id (highColumn m) = 1 := by sorry
