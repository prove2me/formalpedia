-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.dC_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:20:43.668266+00:00
-- url     : https://prove2.me/submissions/c4818fd4-ad4c-4c57-805f-2d4c3c1e300e

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {Y : Type} {m : ℕ} (F G : (Fin (m + 1) → Y) → ℝ) :
    dC (fun y => F y - G y) = fun y => dC F y - dC G y := by
  unfold dC
  funext y
  rw [← Finset.sum_sub_distrib]
  simp only [mul_sub]
end PositivityTheory.KB.JoinReconstruction
