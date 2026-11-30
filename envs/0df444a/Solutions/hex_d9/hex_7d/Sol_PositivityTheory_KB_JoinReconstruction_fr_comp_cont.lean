-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.fr_comp_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:31:20.978306+00:00
-- url     : https://prove2.me/submissions/bef54784-76b0-4404-9e1f-fce1bdb26b0d

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
import Theorems.hex_d8.hex_93.Thm_PositivityTheory_KB_JoinReconstruction_actL_cont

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
theorem _root_.solution {q : ℕ} {ω : Form (HS L N) q} (hω : ContinuousOn ω (Pos L N)) (u : Fin q → HS L N) :
    Continuous fun x => fr ω x u := by
  unfold fr
  have hp : Continuous fun x : Gp L N => actL x ↑(one L N) := actL_cont _
  have hw : Continuous fun x : Gp L N => ω (actL x ↑(one L N)) :=
    hω.comp_continuous hp fun x => (x • one L N).2
  have hu : Continuous fun x : Gp L N => fun i => actL x (u i) :=
    continuous_pi fun i => actL_cont (u i)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact hw.eval hu
end PositivityTheory.KB.JoinReconstruction
