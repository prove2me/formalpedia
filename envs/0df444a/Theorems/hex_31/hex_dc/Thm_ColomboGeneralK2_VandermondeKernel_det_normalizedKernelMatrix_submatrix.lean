-- Prove2me | Theorems.hex_31.hex_dc.Thm_ColomboGeneralK2_VandermondeKernel_det_normalizedKernelMatrix_submatrix
-- name    : ColomboGeneralK2.VandermondeKernel.det_normalizedKernelMatrix_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:57.788456+00:00
-- url     : https://prove2.me/theorems/31dc7792-0422-50e4-99c6-909339550373
-- title:
--   Vandermonde Kernel: det normalized Kernel Matrix submatrix
-- statement:
--   Row normalization preserves every `4 x 4` selected-column determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L197-L205
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L197-L205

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

theorem ColomboGeneralK2.VandermondeKernel.det_normalizedKernelMatrix_submatrix (m : Nat) (x : Fin (2 * m) → K)
    (cols : Fin 4 → Fin (2 * m + 4)) :
    ((normalizedKernelMatrix m x).submatrix id cols).det =
      ((rawKernelMatrix m x).submatrix id cols).det := by sorry
