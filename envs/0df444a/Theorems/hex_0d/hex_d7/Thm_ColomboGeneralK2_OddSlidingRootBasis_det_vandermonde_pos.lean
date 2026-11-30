-- Prove2me | Theorems.hex_0d.hex_d7.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_vandermonde_pos
-- name    : ColomboGeneralK2.OddSlidingRootBasis.det_vandermonde_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:38:36.471971+00:00
-- url     : https://prove2.me/theorems/0dd7cecb-17e0-5c7c-aff8-851cbccada85
-- title:
--   Odd Sliding Root Basis: det vandermonde pos
-- statement:
--   Increasing evaluation points give the positive Vandermonde orientation
--   `prod_{i<j} (y_j-y_i)`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L236-L243
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L236-L243

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem ColomboGeneralK2.OddSlidingRootBasis.det_vandermonde_pos {q : ℕ} {y : Fin q → F} (hy : StrictMono y) :
    0 < (Matrix.vandermonde y).det := by sorry
