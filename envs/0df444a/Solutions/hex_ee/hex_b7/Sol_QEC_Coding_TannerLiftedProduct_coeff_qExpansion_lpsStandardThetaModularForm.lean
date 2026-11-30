-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.coeff_qExpansion_lpsStandardThetaModularForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T05:42:36.484194+00:00
-- url     : https://prove2.me/submissions/6224c04e-7759-4cca-b676-f2d3f6c70942

import Definitions.hex_f4.hex_9d.Def_QEC_Coding_ExpanderCodes_LPSGaussEvaluation
import Definitions.hex_a1.hex_60.Def_QEC_Coding_ExpanderCodes_LPSThetaGaussFourthReduction
import Mathlib.NumberTheory.ModularForms.Basic
import Definitions.hex_87.hex_c9.Def_QEC_Coding_ExpanderCodes_LPSThetaModularForm
import Theorems.hex_42.hex_85.Thm_QEC_Coding_TannerLiftedProduct_coeff_qExpansion_lpsStandardTheta


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Real
open scoped UpperHalfPlane ModularForm MatrixGroups Manifold
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (q : ℕ) (hq : 0<q) (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (lpsStandardThetaModularForm q hq)) =
      ((PowerSeries.coeff n (lpsTraceThetaSeries q) : ℕ) : ℂ) :=
  coeff_qExpansion_lpsStandardTheta q hq n
end QEC.Coding.TannerLiftedProduct
