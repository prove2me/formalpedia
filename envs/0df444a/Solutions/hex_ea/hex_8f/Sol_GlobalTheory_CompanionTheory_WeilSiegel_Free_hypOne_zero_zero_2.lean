-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:45.880478+00:00
-- url     : https://prove2.me/submissions/b32836d6-43ae-4b42-b093-87ebd7dfe2aa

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
theorem solution : hypOne A 0 0 = 0 := by 
  first | rfl | exact map_zero _
