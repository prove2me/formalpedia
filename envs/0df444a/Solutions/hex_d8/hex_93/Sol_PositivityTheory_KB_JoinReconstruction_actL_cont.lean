-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.actL_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:10.15911+00:00
-- url     : https://prove2.me/submissions/2bc9ea83-8a87-40c3-836a-37650f54cab1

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
theorem _root_.solution (h : HS L N) : Continuous fun x : Gp L N => actL x h := by
  unfold actL actM
  refine continuous_induced_rng.2 ?_
  have hi : Continuous fun x : Gp L N => fun w => (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) :=
    continuous_pi fun w => Units.continuous_coe_inv.comp (continuous_apply w)
  refine continuous_pi fun w => ?_
  have hw := (continuous_apply w).comp hi
  exact ((hw.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul hw
end PositivityTheory.KB.JoinReconstruction
