-- Prove2me | solution 1 for GlobalTheory.NormalApprox.unitsIn_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:16.152838+00:00
-- url     : https://prove2.me/submissions/d959bc93-09c1-45db-98ce-84c5a33d9184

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
variable {T : Type} [CommRing T] [IsDomain T]
namespace GlobalTheory.NormalApprox
theorem _root_.solution (S : Finset T) : unitsIn S ≤ nonZeroDivisors (norm S) := fun s hs =>
  mem_nonZeroDivisors_of_ne_zero fun h => (hs : IsUnit (s : T)).ne_zero (by rw [h]; rfl)
end GlobalTheory.NormalApprox
