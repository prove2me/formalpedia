-- Prove2me | solution 1 for GlobalTheory.T.riemannianHaarGauge_exists_pos_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:06:27.735155+00:00
-- url     : https://prove2.me/submissions/357004ee-ae34-4b5d-b7f2-4d2fbb37695c

import Mathlib
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUniqueStatement
import Theorems.hex_5d.hex_b5.Thm_GlobalTheory_GaugeConst_gauge_exists_pos_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool), ∃ c : ℝ, 0 < c ∧ IsGauge ε c ∧ ∀ c', IsGauge ε c' → c' = c := by
  first | exact @GlobalTheory.GaugeConst.gauge_exists_pos_unique | exact GlobalTheory.GaugeConst.gauge_exists_pos_unique | (intros; apply GlobalTheory.GaugeConst.gauge_exists_pos_unique <;> assumption)
end _root_.GlobalTheory.T
