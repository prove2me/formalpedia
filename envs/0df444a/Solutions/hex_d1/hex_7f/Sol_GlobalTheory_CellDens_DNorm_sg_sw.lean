-- Prove2me | solution 1 for GlobalTheory.CellDens.DNorm.sg_sw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:04:50.984274+00:00
-- url     : https://prove2.me/submissions/1d670a97-55da-4219-ad54-1eb75615e2ae

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterizationStatement
import Definitions.hex_1b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobenius
import Theorems.hex_a6.hex_3e.Thm_GlobalTheory_CellDens_DNorm_sw_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.DNorm
variable {k r : ℕ}
namespace GlobalTheory.CellDens.DNorm
theorem _root_.solution (i : Fin (2 * r + k + 1)) : sg k r (sw k r i) = sg k r i := by
  have hi := i.isLt
  have hs := sw_val (k := k) (r := r) i
  unfold sg
  split_ifs at hs <;> split_ifs <;> first | rfl | omega
end GlobalTheory.CellDens.DNorm
