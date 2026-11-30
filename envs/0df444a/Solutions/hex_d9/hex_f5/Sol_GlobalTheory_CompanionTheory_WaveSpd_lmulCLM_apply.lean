-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveSpd.lmulCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:24.449131+00:00
-- url     : https://prove2.me/submissions/5c832fde-6a86-4876-9584-845df66fb84b

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_84.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TranslatedLengthBoundedDerivative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveSpd
theorem _root_.solution (a y : Mat n) : lmulCLM a y = a * y := rfl
end GlobalTheory.CompanionTheory.WaveSpd
