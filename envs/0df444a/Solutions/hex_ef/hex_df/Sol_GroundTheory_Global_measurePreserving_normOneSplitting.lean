-- Prove2me | solution 1 for GroundTheory.Global.measurePreserving_normOneSplitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:30.053378+00:00
-- url     : https://prove2.me/submissions/6473586a-352a-4a9c-a6a2-fcb37945cdc5

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Theorems.hex_f1.hex_26.Thm_GroundTheory_Global_map_normOneSplitting_eq_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory TopologicalSpace Real
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Global
noncomputable section
open IdeleGroup
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) :
    MeasurePreserving (normOneSplitting w) (ideleMeasure K)
      ((normOneMeasure K).prod posRealMeasure) :=
  ⟨(map_continuous _).measurable, map_normOneSplitting_eq_prod w⟩
end GroundTheory.Global
