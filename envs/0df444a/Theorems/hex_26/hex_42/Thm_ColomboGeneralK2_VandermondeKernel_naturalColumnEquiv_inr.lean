-- Prove2me | Theorems.hex_26.hex_42.Thm_ColomboGeneralK2_VandermondeKernel_naturalColumnEquiv_inr
-- name    : ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:18.447134+00:00
-- url     : https://prove2.me/theorems/26428dae-0cbb-5501-a08f-56d8d6d1ebc0
-- title:
--   Vandermonde Kernel: natural Column Equiv inr
-- statement:
--   The Vandermonde Kernel construction uses the natural Column Equiv inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L415-L418
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L415-L418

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

theorem ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inr (m : Nat) (j : Fin 4) :
    naturalColumnEquiv m (Sum.inr j) = highColumn m j := by sorry
