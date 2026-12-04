-- Prove2me | solution 1 for UpperTheory.Host.nonempty_host_over_cyclic_two_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:47.719575+00:00
-- url     : https://prove2.me/submissions/fe45f221-3c82-4b0d-9180-65d4df7977d6

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Theorems.hex_42.hex_26.Thm_UpperTheory_Host_exists_host_over_cyclic_two_power

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open scoped Pointwise
namespace UpperTheory.Host
theorem _root_.solution (R : Ranks) (hφ : R.toFrame = Formalism.HC.cyclicFrame R.e) (he : 2 ≤ R.e) : Nonempty (Host R) :=
  let ⟨H, _⟩ := exists_host_over_cyclic_two_power R hφ he 0 0 ∅
  ⟨H⟩
end UpperTheory.Host
