-- Prove2me | Theorems.hex_37.hex_4f.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_evalMatrix_eq_crossGapProduct_mul_vandermondeProduct
-- name    : ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_eq_crossGapProduct_mul_vandermondeProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:28:53.047124+00:00
-- url     : https://prove2.me/theorems/374f7be0-b2d1-4d13-a2da-ffbb092f012e
-- title:
--   Odd Sliding Root Basis: det eval Matrix eq cross Gap Product mul vandermonde Product
-- statement:
--   Product form of the same determinant identity.  This fixes the
--   orientation as `prod_{i<j} (y_j-y_i)`, with no hidden seam sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L209-L214
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L209-L214

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section

theorem ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_eq_crossGapProduct_mul_vandermondeProduct
    (q : ℕ) (A B : ℕ → R) (y : Fin q → R) :
    (evalMatrix q A B y).det = crossGapProduct q A B *
      ∏ i : Fin q, ∏ j ∈ Ioi i, (y j - y i) := by sorry
