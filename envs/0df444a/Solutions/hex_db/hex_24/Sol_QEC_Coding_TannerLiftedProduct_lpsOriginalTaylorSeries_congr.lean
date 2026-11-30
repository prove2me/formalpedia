-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalTaylorSeries_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:41:27.2452+00:00
-- url     : https://prove2.me/submissions/e24ec286-e166-4452-b7ba-9b5672c7c588

import Definitions.hex_8e.hex_42.Def_QEC_Coding_ExpanderCodes_LPSOriginalModularFunction
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse
import Definitions.hex_59.hex_38.Def_QEC_Coding_ExpanderCodes_LPSOriginalQExpansionArithmetic
import Theorems.hex_49.hex_f8.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalTaylorSeries_coeff

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology UpperHalfPlane ModularForm MatrixGroups
open scoped UpperHalfPlane ModularForm
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution {f g : ℂ→ℂ} (h : f=ᶠ[𝓝 0]g) :
    lpsOriginalTaylorSeries f=lpsOriginalTaylorSeries g := by
  ext n
  rw [lpsOriginalTaylorSeries_coeff,lpsOriginalTaylorSeries_coeff,
    Filter.EventuallyEq.iteratedDeriv_eq n h]
end QEC.Coding.TannerLiftedProduct
