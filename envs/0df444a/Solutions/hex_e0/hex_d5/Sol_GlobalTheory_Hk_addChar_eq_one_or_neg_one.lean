-- Prove2me | solution 1 for GlobalTheory.Hk.addChar_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:40:21.25087+00:00
-- url     : https://prove2.me/submissions/53b038a6-635a-447d-b6a6-cc7db7f71ef8

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteIdealsIn
import Definitions.hex_fc.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayCountThetaFibreCount
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumLamIdealLe
import Definitions.hex_e0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConvRealChar
import Definitions.hex_ce.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberLeAbsDiscrOfFinrankEqTwo
import Definitions.hex_eb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralOfMemRayI
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsImagQuadIntegers
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
import Definitions.hex_be.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLFamRay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk
namespace GlobalTheory.Hk
theorem _root_.solution {G : Type} [AddCommGroup G] (χ : AddChar G ℂ) (h : χ * χ = 1) (g : G) :
    χ g = 1 ∨ χ g = -1 := by
  have : χ g * χ g = 1 := by
    rw [← AddChar.mul_apply, h, AddChar.one_apply]
  exact mul_self_eq_one_iff.1 this
end GlobalTheory.Hk
