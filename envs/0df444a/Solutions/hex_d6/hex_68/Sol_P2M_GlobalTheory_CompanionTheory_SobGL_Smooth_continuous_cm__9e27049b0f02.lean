-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_continuous_cm__9e27049b0f02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:43:07.352501+00:00
-- url     : https://prove2.me/submissions/a580f4b8-9955-4e7d-8031-e543f62f3f3b

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Smooth
namespace GlobalTheory.CompanionTheory.SobGL.Smooth
theorem _root_.solution (n : ℕ) : Continuous (cm (n := n)) := by
  unfold cm
  exact continuous_finset_sum _ fun p _ => (continuous_apply p).smul continuous_const
end GlobalTheory.CompanionTheory.SobGL.Smooth
