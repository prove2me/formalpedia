-- Prove2me | Theorems.hex_02.hex_4c.Thm_ColomboGeneralK2_OddSlidingRootBasis_slidingRoot_natDegree
-- name    : ColomboGeneralK2.OddSlidingRootBasis.slidingRoot_natDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:33:10.096486+00:00
-- url     : https://prove2.me/theorems/024c8457-bf5c-5624-8a7b-b79d8add4127
-- title:
--   Odd Sliding Root Basis: sliding Root nat Degree
-- statement:
--   The Odd Sliding Root Basis construction uses the sliding Root nat Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L48-L57
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L48-L57

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section

theorem ColomboGeneralK2.OddSlidingRootBasis.slidingRoot_natDegree (q : ℕ) (A B : ℕ → R) (v : Fin q) :
    (slidingRoot q A B v).natDegree = q - 1 := by sorry
