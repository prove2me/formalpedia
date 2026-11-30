-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.pos_convex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:10:37.884587+00:00
-- url     : https://prove2.me/submissions/b3913c57-c459-4145-b7f2-8d0eadae0836

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
open ComplexOrder
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution : Convex ℝ (Pos L N) := by
  unfold Pos
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ w => ?_
  have e : mat (a • x + b • y) w = a • mat x w + b • mat y w := by
    ext i j
    rfl
  rw [e]
  exact ((hx w).smul ha).add ((hy w).smul hb)
end PositivityTheory.KB.JoinReconstruction
