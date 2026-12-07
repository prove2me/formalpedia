-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.InertZeta.mem_intL_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:57.14567+00:00
-- url     : https://prove2.me/submissions/61deea03-f8a1-4c47-b676-ec6aca82ab70

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_AdditiveVectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertZeta
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
theorem solution {x : L} : x ∈ Formalism.UG.intL L ↔ Valued.v x ≤ 1 := by 
  exact Iff.rfl
