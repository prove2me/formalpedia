-- Prove2me | Theorems.hex_1b.hex_22.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_coefficientMatrix
-- name    : ColomboGeneralK2.OddSlidingRootBasis.det_coefficientMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:38:33.573587+00:00
-- url     : https://prove2.me/theorems/1b229a87-775c-5a6e-8521-f2ee148c4f7d
-- title:
--   Odd Sliding Root Basis: det coefficient Matrix
-- statement:
--   The coefficient determinant of the monic sliding-root basis is the
--   cross-gap product `prod_{i<j} (B_i - A_j)`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L151-L163
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L151-L163

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section

theorem ColomboGeneralK2.OddSlidingRootBasis.det_coefficientMatrix (q : ℕ) (A B : ℕ → R) :
    (coefficientMatrix q A B).det = crossGapProduct q A B := by sorry
