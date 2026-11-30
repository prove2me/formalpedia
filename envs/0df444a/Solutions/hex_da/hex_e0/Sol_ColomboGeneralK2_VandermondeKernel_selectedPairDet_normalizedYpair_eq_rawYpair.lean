-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.selectedPairDet_normalizedYpair_eq_rawYpair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:22.616815+00:00
-- url     : https://prove2.me/submissions/eacf22df-2105-45fd-96e2-d4ce9725cfb6

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Theorems.hex_31.hex_dc.Thm_ColomboGeneralK2_VandermondeKernel_det_normalizedKernelMatrix_submatrix
import Theorems.hex_29.hex_f3.Thm_ColomboGeneralK2_VandermondeKernel_selectedPairMatrix_rawYpair
import Theorems.hex_3b.hex_48.Thm_ColomboGeneralK2_VandermondeKernel_selectedPairMatrix_normalizedYpair

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat)
    (x : Fin (2 * m) → K) (pairs : List.Vector (Fin (m + 2)) 2) :
    ColomboGeneralK2.selectedPairDet (normalizedYpair m x) pairs =
      ColomboGeneralK2.selectedPairDet (rawYpair m x) pairs := by
  rw [ColomboGeneralK2.selectedPairDet, ColomboGeneralK2.selectedPairDet,
    selectedPairMatrix_normalizedYpair, selectedPairMatrix_rawYpair]
  exact det_normalizedKernelMatrix_submatrix m x (selectedPairedColumn m pairs)
end ColomboGeneralK2.VandermondeKernel
