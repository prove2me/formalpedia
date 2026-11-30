-- Prove2me | Theorems.hex_30.hex_95.Thm_ColomboGeneralK2_VandermondeKernel_mul_horizontalBlocks
-- name    : ColomboGeneralK2.VandermondeKernel.mul_horizontalBlocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:31:20.424195+00:00
-- url     : https://prove2.me/theorems/3095dbb2-1f14-5fe9-b7ec-7a78f4e3ca5c
-- title:
--   Vandermonde Kernel: mul horizontal Blocks
-- statement:
--   The Vandermonde Kernel construction uses the mul horizontal Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L440-L444
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L440-L444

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

theorem ColomboGeneralK2.VandermondeKernel.mul_horizontalBlocks {rows mid low high : Type*}
    [Fintype mid] (M : Matrix rows mid K)
    (L : Matrix mid low K) (H : Matrix mid high K) :
    M * horizontalBlocks L H = horizontalBlocks (M * L) (M * H) := by sorry
