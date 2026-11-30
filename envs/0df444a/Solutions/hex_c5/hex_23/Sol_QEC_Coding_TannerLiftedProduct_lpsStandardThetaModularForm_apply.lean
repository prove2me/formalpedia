-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsStandardThetaModularForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T05:34:30.907206+00:00
-- url     : https://prove2.me/submissions/0ccbc416-640f-4bda-9efe-7bc892243099

import Definitions.hex_f4.hex_9d.Def_QEC_Coding_ExpanderCodes_LPSGaussEvaluation
import Definitions.hex_a1.hex_60.Def_QEC_Coding_ExpanderCodes_LPSThetaGaussFourthReduction
import Mathlib.NumberTheory.ModularForms.Basic
import Definitions.hex_87.hex_c9.Def_QEC_Coding_ExpanderCodes_LPSThetaModularForm

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Real
open scoped UpperHalfPlane ModularForm MatrixGroups Manifold
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (q : ℕ) (hq : 0<q) (z : ℍ) :
    lpsStandardThetaModularForm q hq z = lpsStandardTheta q z := rfl
end QEC.Coding.TannerLiftedProduct
