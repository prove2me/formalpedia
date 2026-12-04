-- Prove2me | solution 1 for GlobalTheory.LeviCut.lpHw_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:08:25.037682+00:00
-- url     : https://prove2.me/submissions/e89e86c6-7192-4e79-bd67-684b7f51be6c

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd
namespace GlobalTheory.LeviCut
theorem _root_.solution {r : ℕ} (μ : Fin r → ℕ) : 0 < fockQ (hw ℚ le_rfl μ) (hw ℚ le_rfl μ) :=
  (fockQPos _ (hw ℚ le_rfl μ) (hw ℚ le_rfl μ)).2 (hwNe ℚ r r le_rfl μ)
end GlobalTheory.LeviCut
