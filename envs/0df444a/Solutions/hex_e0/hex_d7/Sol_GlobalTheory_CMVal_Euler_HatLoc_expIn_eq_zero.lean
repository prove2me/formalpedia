-- Prove2me | solution 1 for GlobalTheory.CMVal.Euler.HatLoc.expIn_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:54:41.573527+00:00
-- url     : https://prove2.me/submissions/2830a52c-a830-41a9-b644-96688d36027d

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValIotaLeOfMem
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_5e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsInCMFieldTwoPrimesDegreeOne
import Definitions.hex_ab.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler GlobalTheory.CMVal.Euler.HatLoc
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]
namespace GlobalTheory.CMVal.Euler.HatLoc
theorem _root_.solution {c : Ideal (OF E)} {v : HeightOneSpectrum (OF E)} (h : ¬ v.asIdeal ∣ c) : expIn c v = 0 :=
  multiplicity_eq_zero.2 h
end GlobalTheory.CMVal.Euler.HatLoc
