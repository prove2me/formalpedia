-- Prove2me | Theorems.hex_29.hex_7c.Thm_GlobalTheory_LeviCut_lpTen_lTensor
-- name    : GlobalTheory.LeviCut.lpTen_lTensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:30.442986+00:00
-- url     : https://prove2.me/theorems/297cbb10-f4c5-57ef-95ac-7d2d51d046b2
-- title:
--   Levi Cut: lp Ten l Tensor
-- statement:
--   The Levi Cut construction uses the lp Ten l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L42-L52

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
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

theorem GlobalTheory.LeviCut.lpTen_lTensor (p q : ℕ) (D D' : Module.End ℚ (MvPolynomial (Fin q × Fin q) ℚ))
    (hD : ∀ f g, fockQ (D f) g = fockQ f (D' g)) (u v : MvPolynomial (Fin p × Fin p) ℚ ⊗[ℚ] MvPolynomial (Fin q × Fin q) ℚ) :
    lpTen p q (LinearMap.lTensor _ D u) v = lpTen p q u (LinearMap.lTensor _ D' v) := by sorry
