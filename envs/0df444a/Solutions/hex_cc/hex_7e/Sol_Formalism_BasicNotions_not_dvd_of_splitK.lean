-- Prove2me | solution 1 for Formalism.BasicNotions.not_dvd_of_splitK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T19:46:32.487748+00:00
-- url     : https://prove2.me/submissions/52bc6482-57ad-4d8c-a9d4-85e246f8a5fd

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Theorems.hex_57.hex_ae.Thm_Formalism_BasicNotions_not_dvd_condN_iff_primeClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.HC
open Formalism Formalism.BasicNotions
variable {φ : Frame} (H : HostRaw φ) {p : ℕ}
variable {H}
namespace Formalism.BasicNotions
theorem _root_.solution (hp : p.Prime) (h : primeClass H p = .splitK) : ¬ p ∣ H.condN := (not_dvd_condN_iff_primeClass H hp).2 (Or.inl h)
end Formalism.BasicNotions
