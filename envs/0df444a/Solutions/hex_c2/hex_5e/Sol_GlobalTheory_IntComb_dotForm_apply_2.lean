-- Prove2me | solution 2 for GlobalTheory.IntComb.dotForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:46.995008+00:00
-- url     : https://prove2.me/submissions/4b5da2b6-e9fc-499d-9f20-da55fe74489c

import Mathlib
import Definitions.hex_f5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantDistributionCharacters
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.IntComb
theorem solution (n : ℕ) (x y : Fin n → ℝ) : dotForm n x y = ∑ i, x i * y i := by 
  rfl
