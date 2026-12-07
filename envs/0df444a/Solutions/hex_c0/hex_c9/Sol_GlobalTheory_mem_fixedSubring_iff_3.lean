-- Prove2me | solution 3 for GlobalTheory.mem_fixedSubring_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:12.66924+00:00
-- url     : https://prove2.me/submissions/ff351a3e-9764-42bd-866f-a0c90c78cec0

import Mathlib
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Pointwise
open GlobalTheory
variable (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A]
theorem solution {a : A} : a ∈ FixedPoints.subring A G ↔ ∀ g : G, g • a = a := by 
  exact Iff.rfl
