-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples___0_cong_b4206119e400
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:05:28.153061+00:00
-- url     : https://prove2.me/submissions/b8e3c21d-9a89-40f2-bdaa-ac214073840b

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_84.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Primes
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Theorems.hex_56.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__modulus0_bfea6e7cf2cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution : π0O - 1 ∈ Ideal.span
    {((H0.QS * H0.q * H0.d * (H0.g 0 * H0.g 1) ^ 2 : ℕ) : 𝓞 H0.E)} := by
  rw [modulus0, Ideal.mem_span_singleton]
  refine ⟨972 * exampleSqrtInteger, ?_⟩
  apply RingOfIntegers.ext
  have e1 : ((π0O - 1 : 𝓞 H0.E) : H0.E) = (e0 : H0.E) * H0.sqd := by
    show π0 - 1 = _
    unfold π0
    ring
  rw [e1]
  push_cast
  show (e0 : H0.E) * H0.sqd = (340969359470621247375035755500209814839550621148435664 : H0.E) * (972 * H0.sqd)
  unfold e0
  push_cast
  ring
end Formalism.BasicNotions.Examples₂
