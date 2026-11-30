-- Prove2me | solution 1 for CrystallineSemistableComparison.CechClassBoundaries.class_zero_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:12:26.238294+00:00
-- url     : https://prove2.me/submissions/265c35f4-e4c0-4c50-9adb-96aae78dc293

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.CechClassBoundaries
theorem _root_.solution {K : Cx.{w} R} (a : K.X 0) (ha : K.d 0 a = 0) : K.cls a ha = 0 ↔ a = 0 := by
  rw [cls_eq_zero, mem_boundaries_zero_iff]
end CrystallineSemistableComparison.CechClassBoundaries
