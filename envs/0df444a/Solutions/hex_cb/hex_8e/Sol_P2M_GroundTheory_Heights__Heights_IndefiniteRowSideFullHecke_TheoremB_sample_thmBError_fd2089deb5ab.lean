-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_thmBError_fd2089deb5ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:30.206079+00:00
-- url     : https://prove2.me/submissions/5a7c3c4e-2a65-4dea-a84c-33e4c72a0a06

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
theorem _root_.solution (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (B : ℕ) :
    (sampleSystem a ha₀ ha₁).IsThmBError B 0 0 (samplePoly a - a • (antisymDelta (Fin 3) 2 * ellPoly)) := by
  intro lam
  show _ = eval lam (samplePoly a) - 1 * (eval lam (a • (antisymDelta (Fin 3) 2 * ellPoly)) + _)
  simp [invForm]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
