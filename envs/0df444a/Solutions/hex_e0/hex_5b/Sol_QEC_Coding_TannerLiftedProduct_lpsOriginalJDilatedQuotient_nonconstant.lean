-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalJDilatedQuotient_nonconstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:05:10.974098+00:00
-- url     : https://prove2.me/submissions/f83a3171-9ad9-4063-9186-f7122e22ca65

import Definitions.hex_8e.hex_42.Def_QEC_Coding_ExpanderCodes_LPSOriginalModularFunction
import Definitions.hex_ca.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSEisensteinDifference
import Definitions.hex_b0.hex_1c.Def_QEC_Coding_ExpanderCodes_LPSOriginalDilatedModularFunction
import Theorems.hex_48.hex_e9.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalJDilated_nonconstant

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular Pointwise
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N : ℕ) (hN : 0<N) :
    ¬∃ c : ℂ, ∀ x, lpsOriginalJDilatedQuotient N hN x=c := by
  rintro ⟨c,hc⟩
  exact lpsOriginalJDilated_nonconstant N hN ⟨c,fun τ => hc ⟦τ⟧⟩
end QEC.Coding.TannerLiftedProduct
