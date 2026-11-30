-- Prove2me | solution 1 for GlobalTheory.LatDom.measurable_dens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:14:07.274361+00:00
-- url     : https://prove2.me/submissions/5d2a1cde-d03a-4acb-b4cb-1a732e5f23ed

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution :
    Measurable fun x : MatInf E j => ENNReal.ofReal ((detNorm E j x)⁻¹ ^ j) :=
  (measurable_detNorm.inv.pow_const j).ennreal_ofReal
end GlobalTheory.LatDom
