-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.mult_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:39.91363+00:00
-- url     : https://prove2.me/submissions/4e61fd13-3cbd-4306-8aa6-f22f2ab37334

import Definitions.hex_ee.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntZero
import Definitions.hex_12.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevelStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Theorems.hex_94.hex_9e.Thm_PositivityTheory_Rg_BcB_CG_mult_continuous
import Theorems.hex_2c.hex_dc.Thm_PositivityTheory_Rg_BcB_CG_mult_hasCompactSupport
import Theorems.hex_bd.hex_51.Thm_PositivityTheory_Rg_BcB_CG_continuous_ent
import Theorems.hex_b2.hex_bb.Thm_PositivityTheory_Rg_BcB_CG_hasCompactSupport_ent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {n : ℕ}
variable {M : KMod n}
variable [MeasurableSpace (G n)] {μ : Measure (G n)} {k : Mat n → (M.V →L[ℂ] M.V)} {val : Inf n → ℂ} {T : ℝ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (h : IsMult μ M k val T) (i j : Ix M) :
    Continuous (fun y : G n => ent M (k y.val) i j) ∧ HasCompactSupport (fun y : G n => ent M (k y.val) i j) :=
  ⟨continuous_ent (mult_continuous h) i j, hasCompactSupport_ent (mult_hasCompactSupport h) i j⟩
end PositivityTheory.Rg.BcB.CG
