-- Prove2me | solution 1 for GlobalTheory.CellDens.DNorm.norm_um
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:16.378079+00:00
-- url     : https://prove2.me/submissions/0a41f9af-1de0-4ac4-b586-ca257209efaa

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterizationStatement
import Definitions.hex_1b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobenius
import Theorems.hex_b2.hex_45.Thm_GlobalTheory_CellDens_DNorm_norm_unrealify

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
theorem _root_.solution {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) ℂ)} (X : lieE S) :
    ∑ i, ∑ j, ‖um X i j‖ ^ 2 = ‖X‖ ^ 2 :=
  norm_unrealify (X : EuclideanSpace ℝ (Fin m × Fin m × Bool))
end GlobalTheory.CellDens.DNorm
