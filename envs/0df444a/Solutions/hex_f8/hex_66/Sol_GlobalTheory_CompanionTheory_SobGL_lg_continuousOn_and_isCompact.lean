-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.lg_continuousOn_and_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:37:18.113119+00:00
-- url     : https://prove2.me/submissions/f792bd6d-d637-4206-a3f2-fd29b115b786

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_CompanionTheory_SobGL_continuousOn_lg
import Theorems.hex_c6.hex_bf.Thm_GlobalTheory_CompanionTheory_SobGL_isCompact_lg_le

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL
namespace GlobalTheory.CompanionTheory.SobGL
theorem _root_.solution :
    ∀ n : ℕ, ContinuousOn (lg (n := n)) (GLs n) ∧ ∀ R : ℝ, IsCompact {y : G n | lg y.val ≤ R} :=
  fun _ => ⟨continuousOn_lg, isCompact_lg_le⟩
end GlobalTheory.CompanionTheory.SobGL
