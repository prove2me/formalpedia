-- Prove2me | solution 1 for GlobalTheory.NormalApprox.mem_norm
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:47:03.052552+00:00
-- url     : https://prove2.me/submissions/9c049e34-e4ab-4256-941a-48f0d48abf5b

import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Mathlib
import Mathlib.Tactic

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
theorem _root_.solution [IsDomain T] {S : Finset T} {x : T} :
    x ∈ norm S ↔ IsIntegral (gen S) x ∧ ∃ s ∈ gen S, s ≠ 0 ∧ s * x ∈ gen S  := by
  intros
  rfl

