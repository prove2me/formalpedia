-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveAll.cut_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:18.460161+00:00
-- url     : https://prove2.me/submissions/13f9b7d7-eed4-40a9-a3d0-022c99a2b9ba

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence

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
open scoped ContDiff Topology
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveAll
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveAll
theorem _root_.solution (hL : LgFacts) (R : ℝ) : ContDiffOn ℝ ∞ (cut R : Mat n → ℝ) (GLs n) := by
  have h : ContDiffOn ℝ ∞ lg (GLs n) := (hL n).2.2.2.1
  exact Real.smoothTransition.contDiff.comp_contDiffOn (contDiffOn_const.sub h)
end GlobalTheory.CompanionTheory.WaveAll
