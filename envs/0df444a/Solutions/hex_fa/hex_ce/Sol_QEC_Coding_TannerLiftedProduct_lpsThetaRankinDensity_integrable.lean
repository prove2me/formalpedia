-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsThetaRankinDensity_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:29:18.36425+00:00
-- url     : https://prove2.me/submissions/e4cf2688-809e-416e-a94e-d9c979c18b71

import Definitions.hex_02.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSCuspPeterssonTrace
import Definitions.hex_86.hex_dd.Def_QEC_Coding_ExpanderCodes_LPSThetaCuspidalRemainder
import Definitions.hex_22.hex_df.Def_QEC_Coding_ExpanderCodes_LPSThetaRankinDensity
import Theorems.hex_67.hex_41.Thm_QEC_Coding_TannerLiftedProduct_lpsCuspPeterssonDensity_integrable


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex MeasureTheory Set UpperHalfPlane Filter Asymptotics Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Modular NNReal ComplexConjugate
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (q : ℕ) [Fact q.Prime] (hq4 : q%4=1) :
    IntegrableOn (lpsThetaRankinDensity q hq4) ModularGroup.fd := by
  let : NeZero ((4*q)^2) := ⟨by have := (Fact.out : q.Prime).pos;positivity⟩
  exact lpsCuspPeterssonDensity_integrable ((4*q)^2) (lpsThetaCuspidalRemainder q hq4)
end QEC.Coding.TannerLiftedProduct
