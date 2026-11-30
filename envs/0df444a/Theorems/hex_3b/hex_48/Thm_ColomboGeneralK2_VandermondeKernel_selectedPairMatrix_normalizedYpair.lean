-- Prove2me | Theorems.hex_3b.hex_48.Thm_ColomboGeneralK2_VandermondeKernel_selectedPairMatrix_normalizedYpair
-- name    : ColomboGeneralK2.VandermondeKernel.selectedPairMatrix_normalizedYpair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:31:18.203173+00:00
-- url     : https://prove2.me/theorems/3b48a91b-ff09-51b6-aaf0-908ec559a00e
-- title:
--   Vandermonde Kernel: selected Pair Matrix normalized Ypair
-- statement:
--   The Vandermonde Kernel construction uses the selected Pair Matrix normalized Ypair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L371-L376
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L371-L376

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

theorem ColomboGeneralK2.VandermondeKernel.selectedPairMatrix_normalizedYpair (m : Nat) (x : Fin (2 * m) → K)
    (pairs : List.Vector (Fin (m + 2)) 2) :
    ColomboGeneralK2.selectedPairMatrix (normalizedYpair m x) pairs =
      (normalizedKernelMatrix m x).submatrix id (selectedPairedColumn m pairs) := by sorry
