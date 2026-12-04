-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_rest_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:45:50.448646+00:00
-- url     : https://prove2.me/submissions/68e88527-fd0c-4708-9299-e880ace8b4c6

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
theorem _root_.solution (i : Fin M) : hypOne A i.succ.succ 0 = 0 := rfl
end GlobalTheory.CompanionTheory.WeilSiegel.Free
