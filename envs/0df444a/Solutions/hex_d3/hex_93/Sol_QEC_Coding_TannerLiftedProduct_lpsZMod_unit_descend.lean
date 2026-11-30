-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsZMod_unit_descend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T21:47:53.508197+00:00
-- url     : https://prove2.me/submissions/6a3e2ac1-6dda-450a-be72-102492755cc7

import Definitions.hex_97.hex_c3.Def_QEC_Coding_ExpanderCodes_LPSGaussSquare
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Definitions.hex_f4.hex_9d.Def_QEC_Coding_ExpanderCodes_LPSGaussEvaluation
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N m : ℕ) [NeZero N] [NeZero m]
    (hm : m ∣ N) (a : ℤ) (ha : IsUnit (a:ZMod N)) : IsUnit (a:ZMod m) := by
  have h := ha.map (ZMod.castHom hm (ZMod m))
  simpa only [map_intCast] using h
end QEC.Coding.TannerLiftedProduct
