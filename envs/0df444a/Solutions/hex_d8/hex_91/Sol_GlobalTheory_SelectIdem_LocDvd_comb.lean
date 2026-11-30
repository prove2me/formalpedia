-- Prove2me | solution 1 for GlobalTheory.SelectIdem.LocDvd.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:32:56.117669+00:00
-- url     : https://prove2.me/submissions/03a16f85-a979-43c5-9f25-fa94d117d43d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_8c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmIdempotentsSelectConjugatePrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.SelectIdem
variable {R : Type*} [CommRing R]
namespace GlobalTheory.SelectIdem
namespace LocDvd
theorem _root_.solution {P : Ideal R} (hP : P.IsPrime) {n x y z : R} (a b : R)
    (hx : LocDvd P n x) (hy : LocDvd P n y) (hz : z = a * x + b * y) : LocDvd P n z := by
  obtain ⟨s, hs, hs'⟩ := hx
  obtain ⟨t, ht, ht'⟩ := hy
  refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
  have : s * t * z = (t * a) * (s * x) + (s * b) * (t * y) := by rw [hz]; ring
  rw [this]
  exact dvd_add (hs'.mul_left _) (ht'.mul_left _)
end LocDvd
end GlobalTheory.SelectIdem
