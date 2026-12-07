-- Prove2me | solution 2 for GlobalTheory.mem_reesShiftIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:16.285674+00:00
-- url     : https://prove2.me/submissions/8a4c903f-47b6-4d74-b45f-ab5f60c41023

import Mathlib
import Definitions.hex_59.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGradedRingKernelLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
theorem solution {R : Type} [CommRing R] {I : Ideal R} (p : reesAlgebra I) :
    p ∈ reesShiftIdeal I ↔ ∀ n, (p : R[X]).coeff n ∈ I ^ (n + 1) := by 
  exact Iff.rfl
