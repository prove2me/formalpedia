-- Prove2me | Theorems.hex_29.hex_f3.Thm_ColomboGeneralK2_VandermondeKernel_selectedPairMatrix_rawYpair
-- name    : ColomboGeneralK2.VandermondeKernel.selectedPairMatrix_rawYpair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:31:13.235321+00:00
-- url     : https://prove2.me/theorems/29f3c2cc-dc2a-59bb-a618-d53984ca4c17
-- title:
--   Vandermonde Kernel: selected Pair Matrix raw Ypair
-- statement:
--   The Vandermonde Kernel construction uses the selected Pair Matrix raw Ypair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L364-L369
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L364-L369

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

theorem ColomboGeneralK2.VandermondeKernel.selectedPairMatrix_rawYpair (m : Nat) (x : Fin (2 * m) → K)
    (pairs : List.Vector (Fin (m + 2)) 2) :
    ColomboGeneralK2.selectedPairMatrix (rawYpair m x) pairs =
      (rawKernelMatrix m x).submatrix id (selectedPairedColumn m pairs) := by sorry
