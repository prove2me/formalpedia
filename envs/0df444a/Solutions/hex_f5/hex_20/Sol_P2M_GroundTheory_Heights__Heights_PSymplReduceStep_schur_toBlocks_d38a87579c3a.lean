-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PSymplReduceStep_schur_toBlocks_d38a87579c3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T04:46:19.058935+00:00
-- url     : https://prove2.me/submissions/90ca4370-f744-4877-b920-2b34952019cd

import Mathlib
import Definitions.hex_61.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsSympl
import Definitions.hex_0e.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSymplReduceStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.PSymplReduceStep
namespace GroundTheory.Heights₂.Heights.PSymplReduceStep
theorem _root_.solution {n : ℕ} (K : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ℝ) :
    (Matrix.of fun i j : Fin n => K.toBlocks₁₁ i.succ j.succ -
        K.toBlocks₁₁ i.succ 0 * K.toBlocks₁₁ 0 j.succ / K.toBlocks₁₁ 0 0) =
      (symplReduce K).toBlocks₁₁ := by
  ext i j
  simp [symplReduce, Matrix.toBlocks₁₁]
end GroundTheory.Heights₂.Heights.PSymplReduceStep
