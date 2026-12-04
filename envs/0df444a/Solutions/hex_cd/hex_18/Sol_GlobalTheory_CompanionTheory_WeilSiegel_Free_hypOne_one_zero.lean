-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:41:42.91669+00:00
-- url     : https://prove2.me/submissions/30330dd3-ff62-4e4f-9e6d-ccfa2713d68a

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free
variable {K : Type} [Zero K] [One K] {M : ℕ} (A : Matrix (Fin M) (Fin M) K)
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free
theorem _root_.solution : hypOne A 1 0 = 1 := rfl
end GlobalTheory.CompanionTheory.WeilSiegel.Free
