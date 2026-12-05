-- Prove2me | solution 1 for UpperTheory.Lit.Bur.BesselFrame.frameMat_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:54:04.899249+00:00
-- url     : https://prove2.me/submissions/5519d4b9-ac42-4586-b164-51571817e535

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselFrame
variable {m r : ℕ} (e f : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ)
    (Fa : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ) (y : Fin (2 * r + m + 1) → ℂ)
namespace UpperTheory.Lit.Bur.BesselFrame
theorem _root_.solution (i j : Fin (2 * r + m + 1)) (h : r + m < j.val) :
    frameMat e f Fa y i j = f i ⟨2 * r + m - j.val, by have := j.isLt; omega⟩ := by
  unfold frameMat
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
end UpperTheory.Lit.Bur.BesselFrame
