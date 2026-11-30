-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LieAlgebraAction.lm_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:31:49.875602+00:00
-- url     : https://prove2.me/submissions/1cb069fc-f6bd-4ba3-b7fb-4fc8a5aae70c

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LieAlgebraAction
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace PositivityTheory.jumpWindows.LieAlgebraAction
theorem _root_.solution {M : LieI ι a} (hM : IsUnit (Matrix.of M)) (Z : LieI ι a) : lm M (lm (invL M) Z) = Z := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hM
  change Matrix.of.symm (Matrix.of M * ((Matrix.of M)⁻¹ * Matrix.of Z)) = Z
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hd]; rfl
end PositivityTheory.jumpWindows.LieAlgebraAction
