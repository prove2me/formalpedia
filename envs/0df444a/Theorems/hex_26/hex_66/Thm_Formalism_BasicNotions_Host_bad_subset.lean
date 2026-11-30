-- Prove2me | Theorems.hex_26.hex_66.Thm_Formalism_BasicNotions_Host_bad_subset
-- name    : Formalism.BasicNotions.Host.bad_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:31:35.889783+00:00
-- url     : https://prove2.me/theorems/26667faa-4e2d-4f5a-81f0-74729404d0bc
-- title:
--   Host: bad subset
-- statement:
--   The Host construction uses the bad subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadPrimes.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadPrimes.lean#L11-L23

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)

theorem Formalism.BasicNotions.Host.bad_subset : Nat.primeFactors (2 * (discr H.E).natAbs) ⊆ H.small ∪ {H.q, H.d} := by sorry
