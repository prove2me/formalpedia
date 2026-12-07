-- Prove2me | solution 3 for GlobalTheory.NormalApprox.mem_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:27.866337+00:00
-- url     : https://prove2.me/submissions/240ab024-1465-4f3e-b226-99968f3c1646

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T]
theorem solution [IsDomain T] {S : Finset T} {x : T} :
    x ∈ norm S ↔ IsIntegral (gen S) x ∧ ∃ s ∈ gen S, s ≠ 0 ∧ s * x ∈ gen S := by 
  exact Iff.rfl
