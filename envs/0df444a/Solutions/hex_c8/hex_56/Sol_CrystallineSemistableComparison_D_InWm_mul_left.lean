-- Prove2me | solution 1 for CrystallineSemistableComparison.D.InWm.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:31:32.044692+00:00
-- url     : https://prove2.me/submissions/8fdc15c8-ccc3-4d92-8554-f9935a455f1a

import Mathlib
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Definitions.hex_1e.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForD
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Theorems.hex_48.hex_45.Thm_CrystallineSemistableComparison_D_inWm_iff
import Theorems.hex_fc.hex_c6.Thm_CrystallineSemistableComparison_D_isLocalRing_Ob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
namespace InWm
theorem _root_.solution (h : ObFacts l) (a : Ainf l) {s : Ainf l} (hs : InWm l s) : InWm l (a * s) := by
  have := isLocalRing_Ob l h
  rw [inWm_iff] at hs ⊢
  rw [map_mul, hs, mul_zero]
end InWm
end CrystallineSemistableComparison.D
