-- Prove2me | solution 1 for GlobalTheory.SelectIdem.LocDvd.of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:28:27.580701+00:00
-- url     : https://prove2.me/submissions/aa152e8b-85ec-4fd4-95b3-75c7a9ec11a3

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
theorem _root_.solution {P : Ideal R} {n : R} (h : n ∉ P) (x : R) : LocDvd P n x :=
  ⟨n, h, dvd_mul_right _ _⟩
end LocDvd
end GlobalTheory.SelectIdem
