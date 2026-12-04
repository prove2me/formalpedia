-- Prove2me | solution 1 for GroundTheory.Global.normOneClassMeasure_univ_toReal_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:00:02.892295+00:00
-- url     : https://prove2.me/submissions/feb9189d-acbf-4a7f-aed0-d807ce05a3da

import Mathlib
import Definitions.hex_10.hex_11.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Theorems.hex_53.hex_b8.Thm_GroundTheory_Global_normOneClassMeasure_univ_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
variable (K)
namespace GroundTheory.Global
theorem _root_.solution : (normOneClassMeasure K Set.univ).toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.2 ⟨normOneClassMeasure_univ_ne_zero K, measure_ne_top _ _⟩
end GroundTheory.Global
