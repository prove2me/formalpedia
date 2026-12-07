-- Prove2me | solution 2 for GlobalTheory.finMu_all_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:06:58.337968+00:00
-- url     : https://prove2.me/submissions/51bc9d8a-d82c-45e0-87d1-4d5337eef4f6

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
import Definitions.hex_f7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuAllData
import Theorems.hex_07.hex_eb.Thm_GlobalTheory_DriftCovolume_finMu_unconditional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), FinMu X :=
  fun _ _ _ _ => GlobalTheory.DriftCovolume.finMu_unconditional
end GlobalTheory
