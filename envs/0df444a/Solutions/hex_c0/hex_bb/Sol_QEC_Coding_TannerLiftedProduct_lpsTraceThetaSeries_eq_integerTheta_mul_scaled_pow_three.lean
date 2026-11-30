-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsTraceThetaSeries_eq_integerTheta_mul_scaled_pow_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T21:42:21.438698+00:00
-- url     : https://prove2.me/submissions/2a2324fc-9453-4c1f-bff7-0565d6da19b9

import Definitions.hex_17.hex_5b.Def_QEC_Coding_ExpanderCodes_FourSquareTheta
import Definitions.hex_af.hex_73.Def_QEC_Coding_ExpanderCodes_LPSTraceQuadraticForm
import Mathlib.RingTheory.PowerSeries.Substitution
import Definitions.hex_6f.hex_7d.Def_QEC_Coding_ExpanderCodes_LPSTraceTheta
import Theorems.hex_4f.hex_83.Thm_QEC_Coding_TannerLiftedProduct_lpsTraceThetaSeries_eq_coordinateProduct
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    {q : ℕ} (hq : 0 < q) :
    lpsTraceThetaSeries q =
      integerThetaSeries * scaledIntegerThetaSeries (2 * q) ^ 3 := by
  rw [lpsTraceThetaSeries_eq_coordinateProduct hq]
  simp [lpsTraceCoordinateThetaSeries, lpsTraceCoordinateRoots,
    integerThetaSeries, scaledIntegerThetaSeries, Fin.prod_univ_four]
  ring
end QEC.Coding.TannerLiftedProduct
