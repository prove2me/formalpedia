-- Prove2me | solution 2 for GlobalTheory.PadicFourierLattice.norm_g
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:38:13.146668+00:00
-- url     : https://prove2.me/submissions/ad6c36a4-0631-4420-84aa-cb3b4bdc5065

import Mathlib
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PadicFourierLattice
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {g : ℕ} [hg : Fact g.Prime] {n : ℕ}
theorem solution : ‖(g : ℚ_[g])‖ = (g : ℝ)⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
